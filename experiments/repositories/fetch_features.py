"""Generate FeatBench task and trial tables. Python 3.10+, standard library."""
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
from pathlib import Path
import re
import time
from urllib.request import urlopen

SHA = '8157fef1578ea61e76e651138a8faef5fb422f9d'
BASE = 'https://raw.githubusercontent.com/THU-Agent/FeatBench/' + SHA + '/'
CACHE = Path('cache')
TASKS = 'dataset/featbench_v1_0.json'
DIGESTS = {
    'dataset/featbench_v1_0.json':
        '11cc5a5e210b6add6faf4ef3841488dd3fb45470916a163bd28eb18fddb8c042',
    'paper_evaluation_results/processed_evaluation_results_deepseekv3.1_agentless.json':
        '7c014e289c00ad1ebf8f9f9f49c13e381c6a7242df69acedebc93767e355bc63',
    'paper_evaluation_results/processed_evaluation_results_deepseekv3.1_traeagent.json':
        '54d3670a4556d01f4c509af39cd8c94fcacf98b177558f0a504caf7b831eaab5',
    'paper_evaluation_results/processed_evaluation_results_doubao_agentless.json':
        '03461f820ac14df52a6255ed2d5ff9c64fc615984bf74f594f0c280a4d3f0a20',
    'paper_evaluation_results/processed_evaluation_results_doubao_traeagent.json':
        '29b031b0fde0c8f7c1c46f1398b0184e68ed1bbde84395dc0c25376a03d1e5e2',
    'paper_evaluation_results/processed_evaluation_results_gpt5_agentless.json':
        '7d53570f98f95175d56137cf3ad021fe7bcfffc9e2ab1c202266ba091516b63e',
    'paper_evaluation_results/processed_evaluation_results_gpt5_traeagent.json':
        '5c961b9a484e6cb8742755dae407d797e5a08754bbcf5648fcb40f14a142a55b',
    'paper_evaluation_results/processed_evaluation_results_qwen3_coder_flash_agentless.json':
        'c1943e3cf8baba102d57527df46a18a136949fa629c6273549b027a80c38fef9',
    'paper_evaluation_results/processed_evaluation_results_qwen3_coder_flash_traeagent.json':
        '31049a2b88be8e1e42fe6ba82152d71479e28db53198d90220f7d14ee04b02b1',
}

def download(name):
    p = CACHE / Path(name).name
    if not p.exists():
        for attempt in range(4):
            try:
                with urlopen(BASE+name, timeout=160) as r:
                    raw = r.read()
                assert hashlib.sha256(raw).hexdigest()==DIGESTS[name]
                p.write_bytes(raw)
                break
            except OSError:
                if attempt==3:
                    raise
                time.sleep(2**attempt)
    assert hashlib.sha256(p.read_bytes()).hexdigest()==DIGESTS[name]
    return p

def write(name,rows):
    with open(name,'w',encoding='utf-8',newline='') as stream:
        writer = csv.DictWriter(stream,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)

def describe(items,tag):
    paths = sorted(set(x['filename'] for x in items))
    assert len(paths)==len(items)>0 and all('|' not in path for path in paths)
    adds = dels = hunks = missing = 0
    for file in items:
        adds += file['additions']
        dels += file['deletions']
        assert file['additions']+file['deletions']==file['changes']
        if not file['patch']:
            missing += 1
            # In this snapshot the missing diffs are entire new files.
            assert file['status']=='added' and file['deletions']==0
            continue
        text = file['patch']
        lines = text.split('\n')
        assert sum(line.startswith('+') for line in lines)==file['additions']
        assert sum(line.startswith('-') for line in lines)==file['deletions']
        hunks += len(re.findall('^@@ ',text,re.M))
    attrs = dict(paths='|'.join(paths),files=len(paths),added=adds,deleted=dels,
                 churn=adds+dels,hunks=hunks,missing_diffs=missing)
    return {tag+'_'+k:v for k,v in attrs.items()}

def features(path):
    rows=[]
    for task in json.loads(path.read_bytes()):
        row={k:task[k] for k in ['instance_id','repo','base_commit','created_at','version']}
        issue = task['problem_statement']
        row.update(problem_chars=len(issue),problem_words=len(issue.split()))
        row.update(describe(task['patch'],'gold'))
        row.update(describe(task['test_patch'],'test'))
        rows.append(row)
    assert len(rows)==len({r['instance_id'] for r in rows})==156
    assert len({r['repo'] for r in rows})==25
    assert sum(r['gold_missing_diffs'] for r in rows)==7
    write('tasks.csv',sorted(rows,key=lambda x:x['instance_id']))
    return {r['instance_id'] for r in rows}

def tests(result, tag, agent, model, suites):
    iid=result['instance_id']
    if 'success_'+tag not in result:
        assert 'error' in result and result['success'] is False
        return None,None
    expected=result['expected_'+tag+'_tests']
    passed=result['passed_'+tag+'_tests']
    assert expected and len(expected)==len(set(expected))
    assert len(passed)==len(set(passed)) and set(passed)<=set(expected)
    assert result['success_'+tag]==(len(passed)==len(expected))
    if agent=='trae-agent':
        suites[iid,tag][model] = (set(expected),set(passed))
    return len(expected),len(passed)

def trial_audit(row,suites):
    # Secondary descriptive diagnostics across four Trae-agent configurations only.
    for tag in ['f2p','p2p']:
        measures=suites[row['instance_id'],tag]
        audit = dict(same_suite=None,common_expected=None,common_passed=None,shared_missed=None)
        if row['agent']=='trae-agent' and len(measures)==4:
            common=set.intersection(*(t for t,p in measures.values()))
            passed=measures[row['model']][1]
            missed=common-set.union(*(p for t,p in measures.values()))
            audit.update(same_suite=int(all(t==common for t,p in measures.values())),
                         common_expected=len(common), common_passed=len(common & passed),
                         shared_missed=len(missed))
        row.update({tag+'_'+k:v for k,v in audit.items()})

def trials(paths, ids):
    suites={(iid,tag):{} for iid in ids for tag in ['f2p','p2p']}
    rows=[]
    matched = set(ids)
    matched_tokens = set(ids)
    seen=set()
    for path in paths:
        outcomes=json.loads(path.read_bytes())
        group={(r['agent'],r['model']) for r in outcomes}
        assert len(group)==1 and not group.intersection(seen)
        seen.update(group)
        agent,model=next(iter(group))
        recorded={r['instance_id'] for r in outcomes}
        assert len(recorded)==len(outcomes)
        if agent=='trae-agent':
            assert recorded-ids=={'coderamp-labs__gitingest-264'} and not ids-recorded
            matched_tokens &= {r['instance_id'] for r in outcomes if r.get('total_tokens')}
        else:
            assert agent=='agentless' and not recorded-ids and len(ids-recorded) in [1,2]
        matched &= recorded
        for result in outcomes:
            if result['instance_id'] not in ids:
                continue
            tokens=result.get('total_tokens')
            if tokens is not None:
                assert agent=='trae-agent' and type(tokens)==int and tokens>0
            assert type(result['success']) is bool
            assert result['success']==(result.get('success_f2p',False) and result.get('success_p2p',False))
            fe,fp=tests(result,'f2p',agent,model,suites)
            pe,pp=tests(result,'p2p',agent,model,suites)
            rows.append(dict(instance_id=result['instance_id'],agent=agent,model=model,
                             resolved=int(result['success']),total_tokens=tokens,
                             error=int('error' in result),retest_error=int('retest_error' in result),
                             retest_note=int('retest_note' in result),
                             feature_pass=int(result['success_f2p']) if 'success_f2p' in result else None,
                             regression_pass=int(result['success_p2p']) if 'success_p2p' in result else None,
                             f2p_expected=fe,f2p_passed=fp,p2p_expected=pe,p2p_passed=pp))
    assert len(rows)==1242 and len(seen)==8 and len(matched)==154
    assert len(matched_tokens)==147 and sum(x['total_tokens'] is not None for x in rows)==613
    assert sum(x['resolved'] for x in rows if x['agent']=='trae-agent')==139
    assert sum(x['resolved'] for x in rows if x['agent']=='agentless')==68
    rows.sort(key=lambda x:(x['agent'],x['model'],x['instance_id']))
    for row in rows:
        trial_audit(row,suites)
    write('trials.csv',rows)
    print('Matched tasks, all configurations:',len(matched))
    print('Complete task-level token records, Trae-agent:',len(matched_tokens))
    print('Available records:',len(rows))

if __name__=='__main__':
    CACHE.mkdir(exist_ok=True)
    with ThreadPoolExecutor(4) as workers:
        sources=dict(zip(DIGESTS,workers.map(download,DIGESTS)))
    ids=features(sources.pop(TASKS))
    trials(sources.values(),ids)
