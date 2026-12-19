"""Re-execute selected FeatBench feature subsets from pinned source archives.
Never use an existing project directory for --cache. The code runs real pytest.
See README.md for exact scope, trust assumptions and dependencies."""
import os,sys,shutil,re,json,subprocess,tarfile,hashlib,argparse,tempfile,csv,concurrent.futures as cf
from pathlib import Path
D=Path(__file__).resolve().parents[2]/'datasets'/'landscapes'
TASKS={'encode/starlette':[2501,2671,2810,2815,2732], 'projectmesa/mesa':[2296], 'pydata/xarray':[9369,9526,9965,9079,9885],'aiogram/aiogram':[1469,1474,1594,1651,1670,1685]}
def load(t,cache):
    root=cache/t['instance_id']
    if root.exists():return root
    fn=args.archives/(t['base_commit']+'.tar.gz')
    assert hashlib.sha256(fn.read_bytes()).hexdigest()==sums[t['base_commit']]
    with tempfile.TemporaryDirectory(dir=cache) as td:
        with tarfile.open(fn,'r:gz') as ar:ar.extractall(td,members=[m for m in ar if m.isfile()],filter='data')
        sub,=Path(td).iterdir()
        assert sub.name.endswith(t['base_commit'])
        sub.rename(root)
    return root
def edits(root,change):
    fn=Path(change['filename'])
    assert fn.is_relative_to('.') and '..' not in fn.parts
    assert change['status']=='modified'
    lines=(root/fn).read_text().splitlines()
    edits=[]
    for part in re.split(r'(?m)^@@ ',change['patch'])[1:]:
        meta,rest=part.split('\n',1)
        pos=int(meta.split()[0][1:].split(',')[0])-1
        prev=[s[1:] for s in rest.splitlines() if s.startswith((' ','-'))]
        repl=[s[1:] for s in rest.splitlines() if s.startswith((' ','+'))]
        assert lines[pos:pos+len(prev)]==prev,(fn,pos)
        edits.append((pos,len(prev),repl))
    return edits
def apply(root,name,changes):
    f=root/name
    lines=f.read_text().splitlines()
    hi=len(lines)
    for pos,n,val in sorted(changes,reverse=True):
        assert pos+n<=hi
        lines[pos:pos+n]=val;hi=pos
    f.write_text('\n'.join(lines)+'\n')
def components(t,root):
    jobs=[c for c in t['patch'] if c['filename'].endswith('.py')]
    ops=[edits(root,c) for c in jobs]
    assert len(ops)<=5 and all(ops)
    sizes=[1]*len(ops)
    while sum(sizes)<min(5,sum(map(len,ops))):
        j=max((i for i in range(len(ops)) if len(ops[i])>sizes[i]),key=lambda i:len(ops[i])/sizes[i])
        sizes[j]+=1
    groups=[]
    for j,(op,k) in enumerate(zip(ops,sizes)):
        for i in range(k):
            groups.append((j,jobs[j]['filename'],op[len(op)*i//k:len(op)*(i+1)//k]))
    return groups
def collect(t):
    root=load(t,args.cache/'sources')
    parts=components(t,root)
    names=lambda kind:[s for s in t[kind].split(', ') if s.split('::')[0] in t['test_files'] and '::' in s]
    feature=names('FAIL_TO_PASS')
    old=sorted(set(names('PASS_TO_PASS'))-set(feature))
    old=old if len(old)<=24 else [old[i*len(old)//24] for i in range(24)]
    assert feature and all(x.split('::')[0] in t['test_files'] for x in feature)
    for c in t['test_patch']:edits(root,c)
    return t,root,parts,feature,old
def run(job):
    (t,root,parts,new,old),mask,rep=job
    id=t['instance_id'];out=args.cache/'logs'/id;out.mkdir(exist_ok=True)
    base=out/(str(mask)+'_'+str(rep))
    if base.with_suffix('.json').exists() and not args.redo:return
    with tempfile.TemporaryDirectory(dir=args.cache/'runs') as td:
        w=Path(td)
        proj=w/'src'
        shutil.copytree(root,proj)
        for c in t['test_patch']:apply(proj,c['filename'],edits(root,c))
        mods={}
        for i,(_,fn,patch) in enumerate(parts):
            if mask>>i&1:mods.setdefault(fn,[]).extend(patch)
        for fn,v in mods.items():apply(proj,fn,v)
        names=new+old
        payload={'new':new,'old':old}
        (w/'names.json').write_text(json.dumps(payload))
        files=sorted({s.split('::')[0] for s in names})
        env=dict(PATH=os.environ['PATH'],HOME=td,LANG='C.UTF-8',TMPDIR=td,PYTHONPATH=str(proj)+os.pathsep+str(Path(__file__).resolve().parent)+os.pathsep+os.environ.get('PYTHONPATH',''),PYTHONHASHSEED='13',PYTHONDONTWRITEBYTECODE='1',PYTEST_DISABLE_PLUGIN_AUTOLOAD='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',TZ='UTC',LABROOT=td)
        cmd=[sys.executable,'-m','pytest','-c',os.devnull,'--rootdir=.', '-p','observe',*(['-p','pytest_lazyfixture'] if id.endswith('-1594') else []),'-p','pytest_asyncio.plugin','-p','pytest_mock','-p','anyio.pytest_plugin','--asyncio-mode=auto' if 'aiogram' in id else '--asyncio-mode=strict','-p','no:cacheprovider','--disable-warnings','--tb=short','-q',*files]
        try:
            p=subprocess.run(cmd,cwd=proj,env=env,capture_output=True,timeout=args.timeout)
            base.with_suffix('.txt').write_bytes((p.stdout+p.stderr)[-10000:])
            rc=p.returncode
        except subprocess.TimeoutExpired:
            rc=124
        result=json.loads((w/'report.json').read_text()) if (w/'report.json').exists() else {}
        result.update(rc=rc,groups=[i for i,_,_ in parts],counts=[len(h) for _,_,h in parts],nnew=len(new),nold=len(old))
        base.with_suffix('.json').write_text(json.dumps(result))
        print(id,mask,rep,rc,len(result.get('tests',{})),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('tasks',type=Path);a.add_argument('archives',type=Path)
    a.add_argument('--cache',type=Path,required=True);a.add_argument('--ids',nargs='*',type=int)
    a.add_argument('--stage',choices=['ends','all','repeat','passing'],default='ends')
    a.add_argument('--redo',action='store_true');a.add_argument('--workers',type=int,default=4)
    a.add_argument('--timeout',type=int,default=40)
    args=a.parse_args();args.cache=args.cache.resolve()
    for x in ('runs','sources','logs'):(args.cache/x).mkdir(parents=True,exist_ok=True)
    sums={r['commit']:r['sha256'] for r in csv.DictReader(open(D/'archives.csv'))}
    assert hashlib.sha256(args.tasks.read_bytes()).hexdigest()=='11cc5a5e210b6add6faf4ef3841488dd3fb45470916a163bd28eb18fddb8c042'
    tasks=[t for t in json.load(open(args.tasks)) if int(t['number']) in TASKS.get(t['repo'],[]) and (not args.ids or int(t['number']) in args.ids)]
    jobs=[]
    for t in tasks:
        x=collect(t);n=2**len(x[2]);print(t['instance_id'],n,flush=True)
        for m in ([0,n-1] if args.stage=='ends' else range(n)):
            if args.stage=='passing':
                record=args.cache/'logs'/t['instance_id']/(str(m)+'_0.json')
                if not record.exists() or (m!=0 and json.loads(record.read_text())['rc']!=0):continue
            jobs.append((x,m,int(args.stage in ('passing','repeat'))))
    with cf.ThreadPoolExecutor(max_workers=args.workers) as pool:
        list(pool.map(run,jobs))
