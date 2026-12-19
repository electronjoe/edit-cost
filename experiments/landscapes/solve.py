"""Optimal adaptive policies for binary edits with empirical proposal feedback.
One submission costs 2 ticks, including the final acceptance. A read costs r
and returns the hidden orientation of all choices in the selected set.
Exact budget recursion with integer masks. No simulation of agent behavior."""
from pathlib import Path
from functools import lru_cache
from collections import Counter,defaultdict
import csv,sys,json,math
D=Path(__file__).resolve().parents[2]/'datasets'/'landscapes'
def partition(values):
    g={}
    for i,v in enumerate(values):
        if v is not None:g[v]=g.get(v,0)|(1<<i)
    return tuple(sorted(g.values()))
def reply(v,mode):
    if not v:return None
    if mode=='opaque':return 1
    if mode=='first':return v[0]
    if mode=='all':return tuple(v)
    if mode=='build':return v[0] if v[0]<0 else 1
    raise ValueError(mode)
def game(x,mode,kind,r,pre):
    F=x['failures'];n=len(F);bits=len(x['groups'])
    assert n==1<<bits and F[-1]==[]
    observed=[reply(v,mode) for v in F]
    if kind=='file':
        masks=[sum(1<<i for i,k in enumerate(x['groups']) if k==j) for j in sorted(set(x['groups']))]
    elif kind=='block':masks=[1<<i for i in range(bits)]
    else:masks=[]
    tests=[partition([observed[a^w] for w in range(n)]) for a in range(n)]
    reads=[partition([m&w for w in range(n)]) for m in masks]
    # One common failure response: consider the all-reject path with all
    # reads returning zero until that transcript has no consistent world.
    # The paid proposals must cover the remaining subcube. Conversely the
    # same cover translated by the observed orientation works for every reply.
    if len(tests[0])==1:
        full=2**n-1
        A=[full^row[0] for row in tests]
        @lru_cache(None)
        def cover(s):
            if s==0:return 0
            b=s&-s
            choices=set(t&s for t in A if t&b)
            return 1+min(cover(s^u) for u in choices if not any(u!=v and u&v==u for v in choices))
        ans=2*n
        for chosen in range(1<<len(masks)):
            paid=sum(m for j,m in enumerate(masks) if chosen>>j&1)
            space=sum(1<<w for w in range(n) if not w&paid)
            ans=min(ans,chosen.bit_count()*r+2*cover(space))
        return ans,cover.cache_info().currsize
    moves=[(2,p,False) for p in dict.fromkeys(tests)] + [(r,p,True) for p in reads]
    # Each action accepts at most P worlds and has K different nonterminal answers.
    # cap[b] is a relaxation for the largest number of worlds solvable in b ticks.
    P=F.count([]);K=len(tests[0]);maxread=max(map(len,reads),default=0)
    cap=[0]
    for b in range(1,2*n+1):
        cap.append(min(n,max(P+K*cap[b-2] if b>=2 else 0,maxread*cap[b-r] if reads and b>=r else 0)))
    @lru_cache(None)
    def feasible(S,b,enabled):
        if not S:return True
        if b<2 or S.bit_count()>cap[b]:return False
        if b>=2*S.bit_count():return True # sequentially submit an accepting value for each remaining world
        # Translating every orientation, proposal and read reply by a common XOR
        # preserves the game. Put one remaining orientation at zero.
        shift=(S&-S).bit_length()-1
        if shift:
            A=S;z=0
            while A:
                j=(A&-A).bit_length()-1;z|=1<<(j^shift);A&=A-1
            return feasible(z,b,enabled)
        candidates=[]
        for c,p,isread in moves:
            if isread and not enabled:continue
            if c>b:continue
            groups=[s&S for s in p if s&S]
            if not groups:return True
            sizes=[s.bit_count() for s in groups]
            if S in groups or max(sizes)>cap[b-c]:continue
            nxt=enabled and (isread or not pre)
            candidates.append((c+2*max(sizes),sum(sizes),c,groups,nxt))
        for _,__,c,groups,nxt in sorted(candidates):
            if all(feasible(s,b-c,nxt) for s in sorted(groups,key=int.bit_count,reverse=True)):return True
        return False
    S=2**n-1;lo=1;hi=2*n if not masks else min(2*n,len(masks)*r+2)
    while hi>lo+1:
        mid=(lo+hi)//2
        if feasible(S,mid,True):hi=mid
        else:lo=mid
    assert feasible(S,hi,True) and not feasible(S,hi-1,True)
    cells=feasible.cache_info().currsize;feasible.cache_clear()
    return hi,cells
def run():
    rows=[]
    for x in json.loads((D/'observations.json').read_text()):
        if not x['primary']:continue
        for mode in ('opaque','first','all'):
            for kind in ('none','block','file'):
                for r in ([0] if kind=='none' else [1,2,4]):
                    for pre in ([False] if kind=='none' else [False,True]):
                        if '--status' in sys.argv:print(x['task'],mode,kind,r,pre,flush=True)
                        price,cells=game(x,mode,kind,r,pre)
                        rows.append([x['task'],mode,kind,r/2,int(pre),price/2,cells])
        print(x['task'],max(k[-1] for k in rows[-39:]),flush=True)
    with (D/'values.csv').open('w') as f:
        w=csv.writer(f);w.writerow('task feedback access read_price frontload optimum states'.split());w.writerows(rows)
    return rows
if __name__=='__main__':run()
