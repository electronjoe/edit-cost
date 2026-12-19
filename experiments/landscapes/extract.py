"""Compress raw pytest observations into families of failed test IDs. No raw text."""
from pathlib import Path
import json,sys,csv,collections
D=Path(__file__).resolve().parents[2]/'datasets'/'landscapes'
source=Path(sys.argv[1])/'logs'
out=[];stats=[]
for d in sorted(source.iterdir()):
    r={int(t.stem.split('_')[0]):json.loads(t.read_text()) for t in d.glob('*_0.json')}
    if not r:continue
    n=max(r)
    if len(r)<n+1:
        print('pending',d.name,len(r),n+1);continue
    assert n+1==2**len(r[n]['groups']) and r[n]['rc']==0 and r[0]['rc'] in (0,1)
    T=r[n]['tests'];Z=r[0]['tests']
    assert set(T)==set(Z) and all(x['groups']==r[n]['groups'] for x in r.values())
    m=r[n]['nnew']
    ids=sorted(k for k,x in T.items() if x[2]=='passed' and Z[k][2]!='skipped')
    assert all(T[k][0]<m or Z[k][2]=='passed' for k in ids)
    ids=sorted(ids,key=lambda k:T[k][0]>=m)
    new=sum(T[k][0]<m for k in ids)
    results=[]
    groups=r[n]['groups'];counts=r[n]['counts']
    for i in range(n+1):
        a=r[i]
        if a['rc']==124: v=[-2]
        elif a['rc'] in (2,4) and not a.get('tests'): v=[-1]
        else:
            assert a['rc'] in (0,1) and a.get('tests') and a.get('issue') is None,(d,i,a['rc'])
            v=[j for j,k in enumerate(ids) if a['tests'].get(k,[None,None,None])[2]!='passed']
        results.append(v)
    keep=results[0]!=[] and [-2] not in results
    out.append(dict(task=d.name,groups=groups,hunks=counts,inputs=len(ids),feature_cases=new,failures=results,primary=keep))
    passing={i for i,v in enumerate(results) if not v}
    minsize=min(i.bit_count() for i in passing)
    essential=n
    for i in passing:essential&=i
    unsafe=sum(1 for i in passing for b in range(len(groups)) if (i|1<<b) not in passing)
    masks=[i for i in range(n+1) if not any(j<new for j in results[i])]
    stats.append([d.name,int(keep),len(groups),sum(counts),max(groups)+1,n+1,len(ids),new,len(results[0]),len(set(map(tuple,results))),results.count([-1]),results.count([-2]),len(passing),minsize,essential.bit_count(),unsafe,len(masks)-len(passing)])
    print(d.name,int(keep),len(passing),minsize,unsafe)
if '--partial' not in sys.argv:assert len(out)==17
(D/'observations.json').write_text(json.dumps(out,indent=1)+'\n')
with (D/'cases.csv').open('w') as f:
    w=csv.writer(f);w.writerow('task primary choices hunks files variants cases feature_cases base_failed patterns build_fail timeouts accepted minimum_bits required_bits nonmonotone_edges feature_only'.split());w.writerows(stats)
