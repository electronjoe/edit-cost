"""Independent minimax check using explicit frozensets of hidden orientations.
Recheck feasibility at the printed budget and infeasibility one tick below.
For a single rejection class enumerate fixed read subsets, then solve the
cover by pivoting on one uncovered world. Other channels are checked by
the general budget recursion without XOR translation pruning."""
import csv,json
from functools import lru_cache
from pathlib import Path
from collections import defaultdict,Counter
from statistics import mean
D=Path(__file__).resolve().parents[2]/'datasets'/'landscapes'
xs={x['task']:x for x in json.loads((D/'observations.json').read_text()) if x['primary']}
rows=list(csv.DictReader(open(D/'values.csv')))
def check(x,fb,access,r,pre,k):
    def results(i):
        v=x['failures'][i]
        if not v:return 'ok'
        if fb=='first':return v[0]
        return tuple(v) if fb=='all' else 'wrong'
    labels=[results(i) for i in range(len(x['failures']))]
    U=frozenset(range(len(labels)))
    m=len(x['groups']); doc=[frozenset([j]) for j in range(m)] if access=='block' else ([frozenset(i for i,v in enumerate(x['groups']) if v==j) for j in sorted(set(x['groups']))] if access=='file' else [])
    def group(f):
        parts=defaultdict(set)
        for w in U:
            v=f(w)
            if v!='ok':parts[v].add(w)
        return frozenset(map(frozenset,parts.values()))
    guesses={group(lambda w:labels[t^w]) for t in U}
    questions={group(lambda w:tuple((w>>i)&1 for i in inds)) for inds in doc}
    if len(set(labels))==2:
        hits=[U-next(iter(g)) for g in guesses]
        @lru_cache(None)
        def cover(S,b):
            if not S:return True
            if b<1 or max(len(h&S) for h in hits)*b<len(S):return False
            pivot=min(S)
            return any(cover(S-h,b-1) for h in hits if pivot in h)
        def can(b):
            spaces={U:0}
            for q in questions:
                cell=next(g for g in q if 0 in g)
                for s,price in list(spaces.items()):
                    spaces[s&cell]=min(price+r,spaces.get(s&cell,10**6))
            return any(cover(S,(b-cost)//2) for S,cost in spaces.items())
    else:
        moves=[(r,h,True) for h in questions]+[(2,h,False) for h in guesses]
        # Relaxing the shape of each continuation to its maximal possible size
        # bounds cardinality at a given budget, without using test identities.
        caps=[0,0]
        for b in range(2,k+1):
            caps.append(min(len(U),max(len(U)-sum(len(part) for part in h)+sum(min(len(part),caps[b-c]) for part in h) for c,h,_ in moves if c<=b)))
        @lru_cache(None)
        def decide(S,b,read):
            if b<2 or len(S)>caps[b]:return False
            options=[]
            for price,h,req in moves:
                if price>b or (req and not read):continue
                children=sorted([v&S for v in h if v&S],key=len,reverse=True)
                if not children:return True
                if children[0]==S or len(children[0])>caps[b-price]:continue
                options.append((len(children[0]),price,children,read and (not pre or req)))
            for _,price,part,next_read in sorted(options,key=lambda t:t[:2]):
                if all(decide(V,b-price,next_read) for V in part):return True
            return False
        def can(b):return decide(U,b,True)
    assert can(k) and not can(k-1),(x['task'],fb,access,r,pre,k)
T={}
for row in rows:
    i,fb,a=row['task'],row['feedback'],row['access']
    r=int(2*float(row['read_price']));pre=int(row['frontload']);k=int(2*float(row['optimum']))
    check(xs[i],fb,a,r,pre,k)
    T[i,fb,a,r,pre]=k/2
assert len(T)==len(xs)*39
def summary(a,q,fb):
    def col(f,access,price,stage=0):return [T[i,f,access,price,stage] for i in xs]
    x=col(fb,a,q);s=col(fb,a,q,1) if a!='none' else x
    y=col('opaque',a,q);z=col(fb,'none',0)
    assert all(i<=min(j,k,l) for i,j,k,l in zip(x,y,z,s))
    return [a,q/2,fb,len(x),mean(x),mean(s),sum(i<min(j,k) for i,j,k in zip(x,y,z)),sum(i<j for i,j in zip(x,s))]
with (D/'summary.csv').open('w') as f:
    w=csv.writer(f);w.writerow('access price feedback tasks mean staged_mean beats_both_singles beats_stage'.split())
    for a in ['none','block','file']:
        for q in ([0] if a=='none' else [1,2,4]):
            for fb in ('opaque','first','all'):w.writerow(summary(a,q,fb))
print('Independent cost check passed',len(T),'games')
