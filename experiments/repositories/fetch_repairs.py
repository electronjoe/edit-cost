"""Rebuild the numeric SWE-bench Verified panel from pinned public sources.

Run from a writable working directory. Requires duckdb only to re-read Parquet.
No raw trajectories or benchmark code are executed.
"""
from concurrent.futures import ThreadPoolExecutor
import csv, hashlib, json, math, pathlib, re, time, urllib.request

HF_REV = '78f471bf655a3137b2e8a75af1501690ec009ec3'
EXP_REV = '40f164d5b8f1d249bf95a6df8b74b577fd8e519d'
TASKS = ('https://huggingface.co/datasets/SWE-bench/SWE-bench_Verified/resolve/'
         + HF_REV + '/data/test-00000-of-00001.parquet')
FOLDER = '20260217_mini-v2.0.0_'
MODELS = '''claude-4-5-haiku-high claude-4-5-opus-high claude-4-5-sonnet-high
claude-4-6-opus deepseek-3-2-high gemini-3-flash-high glm-5-high
gpt-5-2-high gpt-5-mini kimi-k2-5-high minimax-2-5-high'''.split()
URL = 'https://raw.githubusercontent.com/SWE-bench/experiments/' + EXP_REV + '/evaluation/verified/' + FOLDER
CACHE = pathlib.Path('cache')
CACHE.mkdir(exist_ok=True)

def fetch(path, url):
    path = CACHE / path
    if path.exists():
        return path
    for attempt in range(4):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                content = response.read()
            path.write_bytes(content)
            return path
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2**attempt)

def write(name, rows):
    with open(name, 'w', encoding='utf-8', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)

def diff_stats(patch, prefix):
    paths = set()
    hunk = False
    adds = deletes = hunks = 0
    for line in patch.split('\n'):
        if line.startswith('diff --git '):
            m = re.fullmatch(r'diff --git a/(.+) b/(.+)', line)
            assert m, 'Unsupported diff header'
            paths.add(m.group(2))
            hunk = False
        elif line.startswith('@@ '):
            hunk = True
            hunks += 1
        elif hunk:
            adds += line.startswith('+')
            deletes += line.startswith('-')
    assert paths and all('|' not in p for p in paths)
    spans = re.findall(r'^@@ -\d+(?:,(\d+))? \+\d+(?:,(\d+))? @@',patch,re.M)
    assert len(spans)==hunks
    assert sum(int(new or 1)-int(old or 1) for old,new in spans)==adds-deletes
    return {prefix + '_' + k:v for k,v in dict(
        paths='|'.join(sorted(paths)),files=len(paths),added=adds,deleted=deletes,
        churn=adds+deletes,hunks=hunks).items()}

def test_names(ids, prefix):
    paths = set()
    bad = 0
    for case in ids:
        m = re.match(r'^([.\w/\-]+\.py)(?:::|$)', case)
        if m:
            paths.add(m.group(1))
        else:
            bad += 1
    return {prefix+'_to_pass':len(ids),prefix+'_paths':'|'.join(sorted(paths)),
            prefix+'_unparsed':bad}

MULTI_REV = '846e647b9f33c0b51b739d005d13d85493c9af09'
MULTI_TASKS = ('https://huggingface.co/datasets/SWE-bench/SWE-bench_Multilingual/resolve/'
               + MULTI_REV + '/data/test-00000-of-00001.parquet')
MULTI_FOLDER = '20260213_mini-v2.0.0a0_'
MULTI_URL = 'https://raw.githubusercontent.com/SWE-bench/experiments/' + EXP_REV + '/evaluation/multilingual/' + MULTI_FOLDER
MULTI_MODELS = """claude-4-5-haiku claude-4-5-opus claude-4-5-sonnet claude-4-6-opus
deepseek-3-2 gemini-3-flash gemini-3-pro glm-5 gpt-5-2-high gpt-5-mini kimi-k2-5""".split()

# Repository language categories in Appendix A at https://www.swebench.com/multilingual.html
REPOS = {
    'C':'redis/redis jqlang/jq micropython/micropython valkey-io/valkey',
    'C++':'fmtlib/fmt nlohmann/json',
    'Go':'caddyserver/caddy hashicorp/terraform prometheus/prometheus gohugoio/hugo gin-gonic/gin',
    'Java':'google/gson apache/druid projectlombok/lombok apache/lucene reactivex/rxjava javaparser/javaparser',
    'JavaScript/TypeScript':'babel/babel vuejs/core facebook/docusaurus immutable-js/immutable-js mrdoob/three.js preactjs/preact axios/axios',
    'PHP':'phpoffice/phpspreadsheet laravel/framework php-cs-fixer/php-cs-fixer briannesbitt/carbon',
    'Ruby':'jekyll/jekyll fluent/fluentd fastlane/fastlane jordansissel/fpm faker-ruby/faker rubocop/rubocop',
    'Rust':'tokio-rs/tokio uutils/coreutils nushell/nushell tokio-rs/axum burntsushi/ripgrep sharkdp/bat astral-sh/ruff'
}
LANGUAGE = {r:lang for lang,repo in REPOS.items() for r in repo.split()}

def get_tasks(multi=False):
    import duckdb
    if multi:
        p = fetch('multi.parquet', MULTI_TASKS)
        digest = '92abca7cb527b41a9f66d03a26ce441ff7319e3a49f985998fd56be4bb9b08b2'
    else:
        p = fetch('tasks.parquet', TASKS)
        digest = '030cfd7f2a704c4c0226e7f104c725a3b41230b1d3517f9c915ad7ea5be3fa25'
    assert hashlib.sha256(p.read_bytes()).hexdigest() == digest
    db = duckdb.connect()
    result = db.execute('SELECT * FROM read_parquet(?) ORDER BY instance_id', [str(p)])
    fields = [x[0] for x in result.description]
    rows = []
    for record in result.fetchall():
        x = dict(zip(fields,record))
        row = {k:x[k] for k in ['instance_id','repo','base_commit','created_at','difficulty','version'] if k in x}
        if multi:
            row['language'] = LANGUAGE[x['repo']]
        row['problem_chars'] = len(x['problem_statement'])
        row['problem_words'] = len(x['problem_statement'].split())
        row.update(diff_stats(x['patch'], 'gold'))
        row.update(diff_stats(x['test_patch'], 'test'))
        if multi:
            row.update(fail_to_pass=len(x['FAIL_TO_PASS']), pass_to_pass=len(x['PASS_TO_PASS']))
        else:
            row.update(test_names(x['FAIL_TO_PASS'], 'fail'))
            row.update(test_names(x['PASS_TO_PASS'], 'pass'))
        rows.append(row)
    db.close()
    assert len(rows)==len({r['instance_id'] for r in rows})==(300 if multi else 500)
    assert len({x['repo'] for x in rows})==(41 if multi else 12)
    write('multilingual_tasks.csv' if multi else 'tasks.csv', rows)
    return rows

def model_path(model):
    return fetch(model+'.json',URL+model+'/per_instance_details.json')

DIGESTS = {
    'claude-4-5-haiku-high': '4104e3cf041d57048ac22bf1ffc0805b154a064dfcbb1c0666647e4613008533',
    'claude-4-5-opus-high': 'e9657d90a145b9b22db233eb8a796d978ef9f8ecb9434570d0d599a635831907',
    'claude-4-5-sonnet-high': 'c7f61049937deafa6327e0d5f17c0baf482751388530530bb9f5d53ce0fbf7cc',
    'claude-4-6-opus': 'c669276c9b7c23ffe967df0d7cc9f1f6406001ae02095761ddb2ac067103430d',
    'deepseek-3-2-high': '5eeebd0aa53aa6234f36380d14141597f7776b32b0ba1a020dc2abaf005b50c1',
    'gemini-3-flash-high': '6e49e555537839726c02dbbefd45cdf63bbed8c138eaf349d783381ca0716e33',
    'glm-5-high': 'cd139949a7a4044709f28d628c0a6ae9861da3e334033ae736a92a44d1d0a57c',
    'gpt-5-2-high': '8bac088fcc87374906a207a3cf93e25df715546ace895b3a588cc075f6353fd1',
    'gpt-5-mini': 'b98b3f03cf9fbcf0eaa878ccde6d34a72483149ceb04559c90fd52277cb9d1ae',
    'kimi-k2-5-high': '3794b2c4b853845d97cf89db10f4264a0b27ba75f6b1bbbf1e34ddf6fa8a5c1f',
    'minimax-2-5-high': '62a26211006b557f1a31371ee6cf3119be5bdaed43dcce3fe6efedc0912c012c',
}

def multi_model_path(model):
    return fetch('multi_'+model+'.json',MULTI_URL+model+'/per_instance_details.json')

MULTI_DIGESTS = {
    'claude-4-5-haiku': '813ee9ec3b719f7c91d767531d608e8e0ea875a0207a3648e92449e6aa07e3d3',
    'claude-4-5-opus': 'b0263a1d831e7db3de8e8f376ed258a483fa9b9f5342a8bc06fd20f16a542dd7',
    'claude-4-5-sonnet': '662ad07240cfff877076c5898e3bc06783980c6e3656781518500e5873687255',
    'claude-4-6-opus': 'd9d2704f964df64f1eeec13d8eb949fd6581a057802a905beeb937e6498be76a',
    'deepseek-3-2': 'ce52adcae9f64a954d9775f3e044ff5475153a137a8cbb5d0c4c9b4d10d6a167',
    'gemini-3-flash': 'c26bb972ed9aeedb3294c8f45131be2664b7473c3d0ac4b5db16d91981579da3',
    'gemini-3-pro': 'e0feee92a56c228964de71071e9af638a499add375fb8929736bdfaddb78708d',
    'glm-5': '1a53d550f7910c4e2d29b7ed91e6c35db9cacfb785f5bcab7616e2b54253dd07',
    'gpt-5-2-high': '0b7d2328b7792900d96a3113782d8bc124a85459ee89376bb09da1c8ef570d43',
    'gpt-5-mini': '93a5cee6563a9dc10621d6a870baedb307f73e8fa6955182867fb07e59aff497',
    'kimi-k2-5': '4dca6d1dbe304b0b5436d8b98ae685a0c077984655d8713d358334b3bc058740',
}

def get_trials(tasks,multi=False):
    models,locate,digests = ((MULTI_MODELS,multi_model_path,MULTI_DIGESTS)
                            if multi else (MODELS,model_path,DIGESTS))
    ids = {x['instance_id'] for x in tasks}
    rows = []
    with ThreadPoolExecutor(4) as pool:
        for m,path in zip(models,pool.map(locate,models)):
            data = path.read_bytes()
            assert hashlib.sha256(data).hexdigest()==digests[m]
            group = json.loads(data)
            assert set(group)==ids
            for i,row in sorted(group.items()):
                assert isinstance(row['resolved'],bool)
                assert isinstance(row['api_calls'],int) and row['api_calls']>0
                assert math.isfinite(row['cost']) and row['cost']>=0
                rows.append(dict(instance_id=i,model=m,resolved=int(row['resolved']),
                                 api_calls=row['api_calls'],cost=row['cost']))
    assert len(rows)==len(models)*len(ids)
    write('multilingual_trials.csv' if multi else 'trials.csv',rows)
    print('Tasks:',len(tasks),'Trials:',len(rows),'Resolved:',sum(x['resolved'] for x in rows))
    return rows

if __name__=='__main__':
    for multi in [False,True]:
        get_trials(get_tasks(multi),multi)
