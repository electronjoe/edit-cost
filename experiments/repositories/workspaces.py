"""Paired intervention in the search index only. Usage: see project README.
No repository code is imported. Export numeric ranks, with summaries by task."""
import sys,json,hashlib,random,tarfile,collections,csv
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import graphs as g
import duckdb
D=g.ROOT
def records(f):return list(csv.DictReader(open(f)))
def index(arg):
    fold,raw,location=arg
    repo,s=raw['repo'],raw['commit']; name=repo.split('/')[1]
    roots=g.froots[name].split() if fold=='features' else [g.roots.get(name,name)]
    f=Path(location)/(s+'.tar.gz')
    assert hashlib.sha256(f.read_bytes()).hexdigest()==raw['sha256']
    out={}
    with tarfile.open(f,'r:gz') as ar:
        for m in ar:
            path=m.name.partition('/')[2]
            if not m.isfile() or not path.endswith('.py') or not any(path.startswith(root+'/') for root in roots):continue
            if set(path.split('/')) & {'test','tests','testing','benchmarks','examples','__pycache__'} or path.split('/')[-1].startswith('test_'):continue
            out[path]=sorted(g.tokens(ar.extractfile(m).read().decode('utf-8','ignore')+' '+path)&required)
    return (fold,s),out
def test(db):
    masks={}
    for fold,row in tasks:
        r=row['repo'];s=row['snapshot']
        masks[r]=max(masks.get(r,(0,'','')),(int(row['n']),fold,s))
    pool=[((repo,path),set(words)) for repo,(_,fold,s) in sorted(masks.items()) for path,words in sorted(db[fold,s].items())]
    print('pool',len(pool),flush=True)
    tot=0
    with open(D/'results/workspaces.csv','w') as dest:
        w=csv.writer(dest);w.writerow(['panel','instance_id','repo','n','replicate','factor','base_rank','new_rank','intruders','home_ahead','scope_rank'])
        for fold,r in tasks:
            if r['gold_files']!='1' or r['gold_mapped']!='1':continue
            repo=r['repo']; id=r['instance_id']; k0=(repo,r['gold_paths'])
            main=db[fold,r['snapshot']]
            base=[((repo,h),set(b)) for h,b in sorted(main.items())]
            other=[v for v in pool if v[0][0]!=repo]
            n=len(base);assert 3*n<=len(other) and n==int(r['n'])
            # Real file paths are scored without the repository prefix. On ties, order by (repo,path).
            item=base+other; m=len(item);target=next(i for i,x in enumerate(base) if x[0]==k0)
            earlier=np.array([k<k0 for k,_ in item])
            keys=sorted(qs[id])
            docs=[np.array([j for j,(_,t) in enumerate(item) if key in t],dtype=int) for key in keys]
            docs=[j for j in docs if len(j)]
            def rank(order):
                size=len(order)
                choose=np.zeros(m,dtype=bool);choose[order]=True
                score=np.zeros(m)
                for entries in docs:
                    score[entries]+=g.math.log((size+1)/(choose[entries].sum()+1))**2
                better=choose&((score>score[target])|((score==score[target])&earlier))
                return int(better.sum()+1),int(better[n:].sum()),int(better[:n].sum())
            orig=rank(np.arange(n))[0]; assert orig==int(r['gold_first']),(orig,r['gold_first'],id)
            rng=random.Random('foreign2026'+id)
            for i in range(32):
                sample=list(range(n))+rng.sample(range(n,m),3*n)
                for fac in [2,4]:
                    new,decoys,home=rank(sample[:fac*n])
                    w.writerow([fold,id,repo,n,i,fac,orig,new,decoys,home,orig])
            tot+=1
    print(tot,flush=True)
if __name__=='__main__':
    tasks=[];jobs=[]
    q=dict(duckdb.execute("select instance_id,problem_statement from read_parquet(?)",[sys.argv[3]]).fetchall())
    q.update({e['instance_id']:e['problem_statement'] for e in json.load(open(sys.argv[4]))})
    qs={k:g.tokens(v) for k,v in q.items()}
    required=set.union(*qs.values())
    for fold,loc in zip(['data','features'],sys.argv[1:3]):
        rows=records(D/fold/'tasks.csv'); graph={z['instance_id']:z for z in records(D/fold/'graphs.csv')}
        tasks+=[(fold,r|graph[r['instance_id']]) for r in rows]
        jobs+=[(fold,r,loc) for r in records(D/fold/'archives.csv')]
    # Only snapshots that supply the pool or contain a target are needed.
    needed={(fold,r['snapshot']) for fold,r in tasks if r['gold_files']=='1' and r['gold_mapped']=='1'}
    for repo in set(r['repo'] for _,r in tasks):
        _,fold,s=max((int(r['n']),f,r['snapshot']) for f,r in tasks if r['repo']==repo);needed.add((fold,s))
    import multiprocessing
    with ProcessPoolExecutor(max_workers=4,mp_context=multiprocessing.get_context("fork")) as workers:
        db=dict(workers.map(index,[j for j in jobs if (j[0],j[1]['commit']) in needed]))
    test(db)
