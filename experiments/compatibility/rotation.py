"""Exact cycle lengths for a finite compatibility surface; standard library audit.
Pass --solve to regenerate candidate schedules with SciPy. Optimality checked by
matching integer lower witnesses, independent of MIP termination / optimality flags."""
from pathlib import Path
import csv, json, sys, math
IN = OUT = Path(__file__).resolve().parents[2] / 'datasets' / 'compatibility'
with open(IN/'matrix.csv') as f: raw=list(csv.reader(f))
N=len(raw[0])-1; probes=set(range(N))
worlds={int(r[0]):frozenset(i for i,x in enumerate(r[1:]) if x=='1') for r in raw[1:] if '1' in r[1:] and '2' not in r[1:]}
assert len(worlds)==80 and N==163
def altered(include):
    rows=worlds.copy()
    if include:
        rel=list(csv.DictReader(open(IN/'published.csv')))
        # Probe 75 is the only difference of 23.2. For the joint schedules,
        # also require detection of every other release with a difference.
        for j,r in enumerate(rel):
            selected=frozenset(i for i in probes if int(r[str(i)]))
            if selected:rows[-(j+1)]=selected
        assert frozenset([75]) in rows.values()
    return rows
def gen(rows):
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import kron,eye,vstack
    ids=[]
    for j in sorted(rows,key=lambda a:(len(rows[a]),sum(1<<i for i in rows[a]))):
        if not any(rows[i]<=rows[j] for i in ids):ids.append(j)
    small=np.array([[int(j in rows[i]) for j in range(N)] for i in ids])
    # fixed t, maximize sum(t - |D|) over disjoint selected requirements.
    def pack(t):
        b=milp(small.sum(axis=1)-t,integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(small.T,0,1))
        return [ids[i] for i in np.where(b.x>.5)[0]]
    def plan(t,k):
        K=vstack([kron(eye(t),np.vstack((small,-np.ones(N)))),kron(np.ones((1,t)),eye(N))])
        low=np.r_[np.tile(np.r_[np.ones(len(small)),-k],t),np.ones(N)]
        ans=milp(np.zeros(t*N),integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(K,low,np.inf))
        return [np.where(z>.5)[0].tolist() for z in ans.x.reshape((t,N))]
    def lower(t):
        p=pack(t);return N+sum(t-len(rows[i]) for i in p),p
    last=None;result=[]
    for t in range(N,0,-1):
        req,packids=lower(t)
        k=(req+t-1)//t
        if k!=last:result.append((t,k,packids))
        else:result[-1]=(t,k,packids)
        last=k
    return [dict(cycle=t,budget=k,packing=p,schedules=plan(t,k)) for t,k,p in result]
def check(rows,items):
    assert items[-1]['budget']==N
    table=[]
    first=items[0];a=first['packing']
    assert first['budget']==len(a)+1 and sum(len(rows[i]) for i in a)<N
    assert all(rows[i].isdisjoint(rows[j]) for i in a for j in a if i!=j)
    for pos,r in enumerate(items):
        t,k,p,S=r['cycle'],r['budget'],r['packing'],r['schedules']
        assert len(S)==t and 0<k<=N and t>0
        assert set().union(*map(set,S))==probes
        for run in S:
            assert len(set(run))==len(run)<=k and all(not d.isdisjoint(run) for d in rows.values())
        # Achievable k(t) paired with lower bound for k(t)-1 at this t proves
        # the minimum budget at this horizon. To prove horizon minimal at each
        # k, also check infeasibility at t-1 with the largest k in its band.
        assert len(p)==len(set(p)) and all(rows[i].isdisjoint(rows[j]) for i in p for j in p if i!=j)
        u=sum(len(rows[i]) for i in p)
        assert (k-1)*t<N+len(p)*t-u
        high=items[pos+1]['budget']-1 if pos+1<len(items) else N
        if t>1:
            assert high>=k
            # The next packing may be stronger at the shorter horizon.
            witness=next(r for r in items if (high-len(r['packing']))*(t-1)<N-sum(len(rows[j]) for j in r['packing']))
            rp=witness['packing']; outside=N-sum(len(rows[j]) for j in rp)
            assert len(rp)<=k
        else:rp=[];outside=N
        table.append([k,high,t,len(rp),outside,' '.join(map(str,rp))])
    return table
if __name__=='__main__':
    for joint,name in [(False,'rotation'),(True,'release_rotation')]:
        rows=altered(joint); fn=OUT/(name+'.json')
        if '--solve' in sys.argv:
            result=gen(rows)
            check(rows,result)
            fn.write_text(json.dumps(result,indent=None)+'\n')
        items=json.loads(fn.read_text())
        table=check(rows,items)
        with open(OUT/(name+'.csv'),'w') as out:
            w=csv.writer(out);w.writerow(['budget_lo','budget_hi','optimal_cycle','packing_size','outside','packing_ids']);w.writerows(table)
        print(name,[r[:3] for r in table])
