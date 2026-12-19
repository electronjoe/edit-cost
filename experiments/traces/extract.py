"""Summarize publicly logged tool actions, not generated reasoning.
Run from a copy of the project with DuckDB installed. See README.
No submitted code, command or tool response is executed or republished.
"""
import collections, concurrent.futures, csv, gzip, hashlib, json, math, os, re, sys, time
import urllib.request
from pathlib import Path
D=Path(__file__).resolve().parents[2]/'datasets'/'traces'
DATA=D.parent/'repositories'/'data'
MODELS=['claude-4-5-haiku-high','gemini-3-flash-high','gpt-5-2-high','gpt-5-mini']
PUBLIC='https://swe-bench-submissions.s3.amazonaws.com/bash-only/20260217_mini-v2.0.0_'
PARQUET_SHA='030cfd7f2a704c4c0226e7f104c725a3b41230b1d3517f9c915ad7ea5be3fa25'
def csvrows(path):
    with open(path,encoding='utf-8') as f:return list(csv.DictReader(f))
def write(path,rows):
    with open(path,'w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
def url(m,k):
    return f'{PUBLIC}{m}/trajs/{k}/{k}.traj.json'
def get(m,k):
    path=cache/f'{m}--{k}.gz'
    if path.exists():return gzip.decompress(path.read_bytes())
    for i in range(4):
        try:
            with urllib.request.urlopen(url(m,k),timeout=55) as f: raw=f.read()
            assert json.loads(raw)['instance_id']==k
            path.write_bytes(gzip.compress(raw,compresslevel=3,mtime=0))
            return raw
        except OSError:
            if i==3:raise
            time.sleep(2**i)
def source(text):
    # Normalize common nl and grep line-number prefixes. Preserve all internal spacing.
    return {line for x in text.splitlines() if len(x)>=8 and len(line:=re.sub(r'^\s*\d{1,7}[:\-\t]','',x).strip())>=8}
def hunks(patch):
    out=[];h=None
    for x in patch.splitlines():
        if x.startswith('diff --git '):h=None;path=x.split(' b/',1)[1]
        elif x.startswith('@@ '):
            h=set();out.append((path,h))
        elif h is not None and x[:1] in (' ','-'):
            v=x[1:].strip()
            if len(v)>=8:h.add(v)
    return [(path,frozenset(h)) for path,h in out if len(h)>=2 and max(map(len,h))>=16]
def seen(lines,targets):
    for path,t in targets:
        hit=t.intersection(lines)
        if len(hit)>=2 and max(map(len,hit))>=16:return True
    return False
# Detect explicit, literal paths with writes. Intentionally conservative.
write_op=re.compile(r"""(?:\b(?:git\s+apply|apply_patch|(?:sed|perl)\b[^\n]{0,55}?\s-\w*i|tee\s)|(?:^|[;&|])\s*patch\s+-|\.write_(?:text|bytes)\s*\(|\.write\s*\(|\bopen\([^\n]*?,\s*['"][wax]|\*\*\* (?:Update|Add|Delete) File:)""",re.M)
redir=re.compile(r"""(?:\bcat\s*[^\n>]*>+\s*['"]?|\b(?:cp|mv)\s+(?:-\w+\s+)?\S+\s+['"]?)([^"'\s&<>;|]+)""")
def op(c,paths):
    dest=[d.rstrip("'") for d in redir.findall(c)]
    direct=any(d==p or d.endswith('/'+p) for p in paths for d in dest)
    primary=bool(write_op.search(c)) and ('COMPLETE_TASK_AND_SUBMIT_FINAL_OUTPUT' not in c)
    return primary or bool(dest), direct or (primary and any(p in c for p in paths))
runner=re.compile(r"""(?:^|[\s/;&|])(?:pytest|py\.test|(?:\.\./)?runtests(?:\.py)?|unittest|tox|nosetests|manage\.py\s+test|django-admin\s+test)(?=$|[\s;&|])""")
repro=re.compile(r"""\bpython(?:3(?:\.\d+)?)?\s+(?:(?:-\w+)\s+)*(?:\S*/)?(?:repro|test|debug|check|verify|example|demo|run_)[\w.-]*\.py\b""")
loud=re.compile(r'(?i)(?:AssertionError|\bFAIL(?:ED|URE)?\b|\d+ failed\b|^F\b|Traceback \(most recent call last\)|E\s+assert\b)',re.M)
env=re.compile(r'(?i)(?:ModuleNotFoundError|ImportError:|command not found|No module named |not recognized as an internal|No such file or directory|unrecognized arguments|no tests ran|collected 0 items|ERROR collecting)')
passed=re.compile(r'(?m)(?:\b[1-9]\d* passed\b|^OK\b|^Ran [1-9]\d* tests?.*?\n\s*OK\b)')
failtest=re.compile(r'(?m)(?:\bFAILED\b|\b[1-9]\d* failed\b|^FAIL: |^FAIL\b|\bAssertionError\b)')
readop=re.compile(r'(?:^|[;&|])\s*(?:cat|grep|sed|head|tail|awk|nl|rg|less|more|cut)\s')
def summarize(item):
    m,k=item
    raw=get(m,k);sha=hashlib.sha256(raw).hexdigest()
    if (m,k) in frozen:assert sha==frozen[m,k],(m,k,'SHA-256')
    t=json.loads(raw)
    stat=t['info']['model_stats'];ref=trials[k,m]
    assert t['instance_id']==k and int(ref['api_calls'])==stat['api_calls'],(m,k,'calls')
    assert abs(float(ref['cost'])-stat['instance_cost'])<1e-7,(m,k,'cost')
    taskspec=tasks[k];targets,issue=known[k]
    paths=taskspec['gold_paths'].split('|')
    eligible={p for p,h in targets}
    found={};matched_paths=set();strict_found=set();strict_hunks=set();named=set()
    controlled_targets=known[controls[k]][0]
    sub=t['info'].get('submission') or ''
    subpaths=set(re.findall(r'^diff --git a/.+? b/(.+)$',sub,re.M))
    overlap=int(bool(set(paths)&subpaths))
    r=dict(instance_id=k,model=m,repo=taskspec['repo'],resolved=int(ref['resolved']),api_calls=int(ref['api_calls']),
           submitted=int(t['info']['exit_status']=='Submitted'),paths_final=len(subpaths),target_final=overlap,
           gold_files=int(taskspec['gold_files']),gold_hunks=int(taskspec['gold_hunks']),eligible_hunks=len(targets),eligible_files=len(eligible),
           issue=int(seen(issue,targets)),version=t['info']['mini_version'])
    first={x:None for x in ('target_named','target_named_all','anchor','anchor_all','anchor_files','anchor_control','strict_anchor','strict_all','strict_files','anchor_at_any','first_edit','first_any_source','first_successful_edit','first_probe','post_probe','post_runner','post_loud','post_specific','post_named','first_after_loud','explicit_diff','first_assert_pass','first_assert_fail','retry_pass','retry_check','retry_edit','retry_assert_error','first_after_post_runner','first_after_assert_pass','first_after_assert_fail','first_after_specific','first_after_named','post_explicit_pass','post_probe_loud','probe_fix','repeat_pass','repeat_clean','repeat_fixed','repeat_failed')}
    cnt=collections.Counter()
    def mark(x):
        if first[x] is None:first[x]=step
    pending={};step=0;done={};last_edit=0
    for msg in t['messages'][2:]:
        extra=msg.get('extra') or {}
        if msg.get('role')=='exit':continue
        if 'actions' in extra:
            step+=1
            for a in extra['actions']:
                cid=a['tool_call_id']
                if cid in pending:cnt['dup']+=1
                cmd=a['command'];pending[cid]=(cmd,step)
                if any(p in cmd for p in paths):
                    mark('target_named')
                    named.update(p for p in paths if p in cmd)
                    if len(named)==len(paths):mark('target_named_all')
                writing,modifying=op(cmd,paths)
                if writing and '.py' in cmd:mark('first_any_source')
                if modifying:
                    mark('first_edit');cnt['target_edits']+=1
                    last_edit=step
                    for old in ['post_runner','first_assert_pass','first_assert_fail']:
                        if first[old] and step>first[old]:mark('first_after_'+old.removeprefix('first_'))
                    for x in ('loud','specific','named'):
                        if first['post_'+x] and step>first['post_'+x]:mark('first_after_'+x)
                cnt['actions']+=1
            continue
        if 'returncode' not in extra:
            cnt['nonstandard']+=1
            continue
        cid=msg.get('call_id',msg.get('tool_call_id'))
        if cid not in pending:cnt['unpaired']+=1;continue
        cmd,action_step=pending.pop(cid)
        if action_step!=step:cnt['late']+=1;continue
        ret=extra['returncode'];out=msg.get('output',msg.get('content',''))
        if not isinstance(out,str):cnt['undefined']+=1;continue
        writing,modifying=op(cmd,paths)
        if modifying and ret==0:mark('first_successful_edit')
        if re.search(r'\bgit\s+(?:diff|status)\b',cmd) and any((' b/'+p) in out or (' M '+p) in out for p in paths):mark('explicit_diff')
        if not first['first_edit'] and not writing:
            sig=source(out)
            for j,(p,h) in enumerate(targets):
                hit=sig.intersection(h)
                if len(hit)<2 or max(map(len,hit))<16:continue
                mark('anchor')
                found.setdefault(j,step);matched_paths.add(p)
                if not first['first_any_source']:mark('anchor_at_any')
                if len(found)==len(targets):mark('anchor_all')
                if len(matched_paths)==len(paths):mark('anchor_files')
                if (p in cmd and readop.search(cmd) and '<<' not in cmd and 'git diff' not in cmd
                        and not any(z in cmd for z in hit)):
                    mark('strict_anchor');strict_found.add(p);strict_hunks.add(j)
                    if len(strict_found)==len(paths):mark('strict_files')
                    if len(strict_hunks)==len(targets):mark('strict_all')
            if seen(sig,controlled_targets):mark('anchor_control')
        head=cmd.split('\n',1)[0]
        # The same literal (trimmed) command can be retried. No shell execution.
        check=bool(runner.search(head))
        broad=check or bool(repro.search(head))
        if not broad or writing:continue
        mark('first_probe');cnt['probes']+=1
        if not first['first_successful_edit'] or step<=first['first_successful_edit']:continue
        mark('post_probe');cnt['post_probes']+=1
        fail=ret!=0 and bool(loud.search(out))
        spec=fail and bool(failtest.search(out)) and not env.search(out)
        clean=ret==0 and bool(passed.search(out)) and not failtest.search(out)
        if fail:mark('post_probe_loud')
        if check:
            if first['post_specific'] and not first['retry_check'] and first['post_specific']<step:
                mark('retry_check')
                if clean:mark('retry_pass')
                if fail:mark('retry_assert_error')
                if first['post_specific']<last_edit<step:mark('retry_edit')
            if not first['first_assert_pass'] and not first['first_assert_fail']:
                if clean:mark('first_assert_pass')
                if spec:mark('first_assert_fail')
            mark('post_runner')
            if clean:mark('post_explicit_pass')
            if fail:mark('post_loud')
            if spec:
                mark('post_specific')
                if any(p in out for p in paths):mark('post_named')
        key=cmd.strip()
        if key in done:
            prior,prior_spec,prior_check=done.pop(key)
            if clean and prior<last_edit<step:mark('probe_fix')
            if prior_spec and prior_check and check:
                if clean:mark('repeat_pass')
                if prior<last_edit<step:
                    if clean:mark('repeat_fixed')
                    if fail:mark('repeat_failed')
                elif clean:mark('repeat_clean')
        if fail:done[key]=(step,spec,check)
    cnt['recorded_turns']=step
    cnt['unused']=len(pending)
    r.update(first)
    r.update(seen_hunks=len(found),seen_files=len(matched_paths),strict_hunks=len(strict_hunks),strict_files_count=len(strict_found))
    r.update({q:cnt[q] for q in 'recorded_turns actions target_edits probes post_probes nonstandard unpaired late undefined dup unused'.split()})
    return r,dict(model=m,instance_id=k,bytes=len(raw),sha256=sha)
if __name__=='__main__':
    import duckdb
    from argparse import ArgumentParser
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('parquet',type=Path);ap.add_argument('cache',type=Path)
    ap.add_argument('--workers',type=int,default=6)
    args=ap.parse_args()
    cache=args.cache;cache.mkdir(parents=True,exist_ok=True)
    assert hashlib.sha256(args.parquet.read_bytes()).hexdigest()==PARQUET_SHA
    queries=duckdb.execute('SELECT instance_id, patch, problem_statement FROM read_parquet(?)',[str(args.parquet)]).fetchall()
    tasks={r['instance_id']:r for r in csvrows(DATA/'tasks.csv')}
    trials={(r['instance_id'],r['model']):r for r in csvrows(DATA/'trials.csv')}
    known={k:(hunks(p),source(q)) for k,p,q in queries}
    controls={}
    for k in tasks:
        ids=sorted(i for i in tasks if tasks[i]['repo']==tasks[k]['repo'])
        controls[k]=ids[(ids.index(k)+1)%len(ids)]
    manifest=D/'manifest.csv'
    frozen={(r['model'],r['instance_id']):r['sha256'] for r in csvrows(manifest)} if manifest.exists() else {}
    jobs=[(m,k) for m in MODELS for k in sorted(tasks)]
    assert len(jobs)==2000 and (not frozen or set(jobs)==set(frozen))
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        out,hashes=zip(*pool.map(summarize,jobs))
    write(D/'runs.csv',out)
    if not frozen:write(manifest,hashes)
