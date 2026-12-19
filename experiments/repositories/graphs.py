"""Unpack no files and execute no repository code. Build approximate graphs and issue-only rankings.
python graphs.py <source archive folder> <SWE-bench Verified test parquet>"""
import csv,sys,tarfile,ast,hashlib,collections,itertools,re,math,concurrent.futures,warnings,os
from pathlib import Path
warnings.filterwarnings('ignore',category=SyntaxWarning)
ROOT=Path(__file__).resolve().parents[2]/'datasets'/'repositories'
feat='--features' in sys.argv
D=ROOT/('features' if feat else 'data')
froots={'opcua-asyncio':'asyncua','WeasyPrint':'weasyprint','faststream':'faststream','aiogram':'aiogram','cfn-lint':'src/cfnlint','conan':'conan conans','dynaconf':'dynaconf','starlette':'starlette','fonttools':'Lib/fontTools','datasets':'src/datasets','smolagents':'src/smolagents','instructlab':'src/instructlab','dvc':'dvc','pyjwt':'jwt','jupyter-ai':'packages/jupyter-ai/jupyter_ai packages/jupyter-ai-magics/jupyter_ai_magics','datamodel-code-generator':'src/datamodel_code_generator datamodel_code_generator','python-sdk':'src/mcp','openai-agents-python':'src/agents','mesa':'mesa','PyBaMM':'src/pybamm pybamm','xarray':'xarray','reflex':'reflex','bolt-python':'slack_bolt','dspy':'dspy','tox':'src/tox'}
roots={'django':'django','sphinx':'sphinx','matplotlib':'lib/matplotlib','scikit-learn':'sklearn','pytest':'src/_pytest','flask':'src/flask'}
word=re.compile(r'[a-zA-Z_][a-zA-Z_0-9]{2,}')
def tokens(s):return {w.lower() for w in word.findall(s)}
def reach(roots,E):
    seen=set(roots);stk=list(roots)
    while stk:
        a=stk.pop()
        for u in E.get(a,()):
            if u not in seen:seen.add(u);stk.append(u)
    return len(seen)
def read(fn):return list(csv.DictReader(open(D/fn,encoding='utf-8')))
def parse(data,path,mod):
    try: tree=ast.parse(data); err=0
    except (SyntaxError,ValueError):tree=ast.Module(body=[],type_ignores=[]);err=1
    imports=set()
    for n in ast.walk(tree):
        if isinstance(n,ast.Import):imports.update(a.name for a in n.names)
        if isinstance(n,ast.ImportFrom):
            ref=n.module or ''
            if n.level:
                depth=n.level-int(path.endswith('/__init__.py'))
                parts=mod.split('.')
                ref='.'.join((parts[:-depth] if depth else parts)+([ref] if ref else []))
            if ref:imports.add(ref)
            imports.update(ref+'.'+a.name for a in n.names)
    return imports,tokens(data.decode('utf-8','ignore')+' '+path),len(data.splitlines()),err
def one(args):
    raw, loc, selected=args
    s=raw['commit'];repo=raw['repo'];name=repo.split('/')[1];root=roots.get(name,name)
    f=Path(loc)/(s+'.tar.gz'); assert hashlib.sha256(f.read_bytes()).hexdigest()==raw['sha256']
    content={};names={};inv=collections.defaultdict(list);fail=0;lines=0
    with tarfile.open(f,'r:gz') as ar:
        for m in ar:
            path=m.name.partition('/')[2]
            if feat:
                root=next((rt for rt in froots[name].split() if path.startswith(rt+'/')), '---')
            if not m.isfile() or not path.endswith('.py') or not path.startswith(root+'/'):continue
            if set(path.split('/')) & {'test','tests','testing','benchmarks','examples','__pycache__'} or path.split('/')[-1].startswith('test_'):continue
            mod=path[len(root)-len(root.split('/')[-1]):].removesuffix('.py').replace('/','.').removesuffix('.__init__')
            data=ar.extractfile(m).read()
            imports,terms,locs,err=parse(data,path,mod);fail+=err;lines+=locs
            names[mod]=path;content[path]=(imports,terms)
            for t in sorted(terms):inv[t].append(path)
    n=len(content);assert n,repo
    out={i:set() for i in content};rev={i:set() for i in content}
    for path,(imports,terms) in content.items():
        for j in imports:
            if j in names and names[j]!=path:out[path].add(names[j]);rev[names[j]].add(path)
    ret=[]
    for b,q in selected:
        terms=tokens(q);score=dict.fromkeys(content,0.);signals=0
        for w in sorted(terms):
            docs=inv.get(w)
            if not docs:continue
            signals+=1
            val=math.log((n+1)/(1+len(docs)))**2
            for j in docs:score[j]+=val
        # Rare matches count more. Break ties lexicographically, including scores of zero.
        rank=sorted(score,key=lambda x:(-score[x],x));top=rank[0];mx=score[top]
        paths=set(b['gold_paths'].split('|'));known=paths.intersection(score);idx={x:i+1 for i,x in enumerate(rank)}
        best=min([idx[x] for x in known],default=n+1);worst=max([idx.get(x,n+1) for x in paths])
        # Exploratory proxy. For each rare issue token, at least one file
        # containing it must appear in the cover. No assertion of necessity.
        rt={w for w in terms if 1<=len(inv.get(w,()))<=5}
        rareleft=set(rt);anchors=[]
        while rareleft:
            counts=collections.Counter(j for w in rareleft for j in inv[w])
            chosen=min(counts,key=lambda j:(-counts[j],j))
            anchors.append(chosen);rareleft-=content[chosen][1]
        row=dict(instance_id=b['instance_id'],snapshot=s,at_base=int(s==b['base_commit']),n=n,loc=lines,edges=sum(map(len,out.values())),syntax_errors=fail,
          rare=len(rt),rare_files=len(anchors),unique_files=len({inv[w][0] for w in rt if len(inv[w])==1}),rare_reach=reach(anchors,rev),terms=len(terms),matched=signals,top_score=mx,margin=(mx-score[rank[1]])/(mx or 1),near=sum(x>=mx*.8 for x in score.values()),
          top_in=len(rev[top]),top_out=len(out[top]),top_dependents=reach([top],rev),top_dependencies=reach([top],out),
          gold_mapped=len(known),gold_first=best,gold_last=worst,gold_neighbours=len(set().union(*(rev[x]|out[x] for x in known))-known),gold_dependents=reach(known,rev),gold_dependencies=reach(known,out))
        ret.append(row)
    print(repo,raw['version'],n,fail,len(ret),flush=True);return ret
if __name__=='__main__':
    if feat:
        import json
        query={e['instance_id']:e['problem_statement'] for e in json.load(open(sys.argv[2]))}
    else:
        import duckdb
        query=dict(duckdb.execute("select instance_id,problem_statement from read_parquet(?)",[sys.argv[2]]).fetchall())
    tasks=read('tasks.csv');items=read('archives.csv')
    jobs=[(row,sys.argv[1],[(t,query[t['instance_id']]) for t in tasks if ((t['base_commit']==row['commit']) if feat else ((t['repo'],t['version'])==(row['repo'],row['version'])))]) for row in items]
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as pool:
        rows=list(itertools.chain.from_iterable(pool.map(one,jobs)))
    assert len(rows)==len(tasks)
    with open(D/'graphs.csv','w') as f:
        z=csv.DictWriter(f,fieldnames=rows[0]);z.writeheader();z.writerows(sorted(rows,key=lambda r:r['instance_id']))
