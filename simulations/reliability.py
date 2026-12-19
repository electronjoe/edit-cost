"""Chain of modules. Exact integer / rational calculations and seeded Monte Carlo.
Here 'independent' refers to failures of the two mechanisms within a vertex.
The correlated and independent arms both assume independence across vertices.
A separate global outage arm relaxes that last requirement.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import math,csv
import numpy as np
D=Path(__file__).resolve().parents[1]/'datasets'/'reliability'
def counts(N,p):
    q=1-p
    # Expected number of maximal w-blocks with 0, 1 or 2 closed boundaries.
    ans=[p**(w-1)*(2*q+(N-w-1)*q*q) for w in range(1,N)]+[p**(N-1)]
    assert sum(ans)==1+(N-1)*q
    assert sum(i*v for i,v in enumerate(ans,1))==N
    return ans
def price(N,p,d,global_loss=False):
    w=counts(N,p);raw=sum(j*(2**i-1) for i,j in enumerate(w,1))
    risk=lambda i:d if global_loss else d**i
    value=1+sum(j*(1+risk(i)*(2**i-2)) for i,j in enumerate(w,1))
    assert value<=1+raw
    if global_loss:return value
    # Check the recurrences for the two exponential moments f(w)=x^w.
    def rec(x):
        first=x;rest=0
        for _ in range(N-1):
            rest+=(1-p)*first
            first=p*d*x*first+(1-p)*x
        return d*(first+rest)
    f=sum(j*(2**i-1) for i,j in enumerate(counts(N,p*d),1))
    joint=rec(2)-rec(1)
    assert joint==sum(j*risk(i)*(2**i-1) for i,j in enumerate(w,1))
    if p*d<1:
        assert d*((1-p)/(1-p*d))**2*f<=joint<=d*f
    assert value==1+sum(w)+rec(2)-2*rec(1)
    return value
def cap(N,p,R):
    mu=1+sum(z*min(2**w-1,R) for w,z in enumerate(counts(N,p),1))
    h=min((R+1).bit_length()-1,N)
    t=R+1-2**h
    closed=1+sum((2*p)**j*(1+(N-j-1)*(1-p)) for j in range(h))
    if h<N:closed+=t*p**h*(1+(N-h-1)*(1-p))
    assert closed==mu
    return mu
def enum(N,p,d):
    # Enumerate edges and all blind flags for small N rather than use d^w.
    mean=0
    for bits in product([False,True],repeat=2*N-1):
        edges,blind=bits[:N-1],bits[N-1:]
        prob=p**sum(edges)*(1-p)**edges.count(False)*d**sum(blind)*(1-d)**blind.count(False)
        z=1;start=0
        for j,flag in enumerate(edges+(False,),1):
            if not flag:
                z+=2**(j-start)-1 if all(blind[start:j]) else 1;start=j
        mean+=z*prob
    return mean
def simulate(N,reps,seed):
    # Sites independent. Couple arms with identical boundary and lookup draws.
    rng=np.random.default_rng(seed)
    # P(unresolved)=.9, lookup misses with probability .7, diagnostic
    # also misses with probability .7. One arm shares the same miss,
    # another uses independent draws.
    width=np.zeros(reps,dtype=int)
    live=np.ones((2,reps),dtype=bool)
    cost=np.ones((2,reps),dtype=float)
    for j in range(N):
        width+=1
        missing=rng.integers(10,size=(2,reps))<7
        live[0]&=missing[0]&missing[1]
        live[1]&=missing[0]
        end=rng.integers(10,size=reps)==0 if j<N-1 else np.ones(reps,dtype=bool)
        cost[:,end]+=1+(np.exp2(width[end])-2)*live[:,end]
        width[end]=0;live[:,end]=True
    return [(N,tag,reps,float(np.median(c)),float(np.quantile(c,.99)),c.mean(),c.max()) for tag,c in zip(['independent','shared'],cost)]
def table(name,keys,rows):
    with (D/(name+'.csv')).open('w') as fp:
        w=csv.writer(fp);w.writerow(keys.split());w.writerows(rows)
if __name__=='__main__':
    p=F(9,10);rows=[];sims=[];cost=[]
    for tag,d in [('disjoint_success',F(2,5)),('independent',F(49,100)),('critical',F(5,9)),('shared',F(7,10)),('no_help',F(1)),('global_one_percent',F(1,100))]:
        for n in [4,8,16,32,64,128,256,512,1024]:
            v=price(n,p,d,tag.startswith('global'))
            rows.append([tag,n,float(p),float(d),float(v),math.log2(float(v)),v.numerator,v.denominator])
        if not tag.startswith('global'):
            for n in range(1,7): assert enum(n,p,d)==price(n,p,d)
    for n in [16,32,64,128]:sims+=simulate(n,50000,9142026+n)
    for n in [4,8,16,32,64,128,256]:
        for prob in (F(1,4),F(1,2),F(3,4),F(9,10)):
            for r in sorted(set([1,2,3,6,7,15,16,31,127,n,n**2,2**n-1])):
                mu=cap(n,prob,r)
                if prob==F(1,2) and math.log2(r+1).is_integer():
                    h=min(n,(r+1).bit_length()-1)
                    assert 4*(mu-1)==h*(2*n+3-h)
                cost.append([n,float(prob),r,float(mu),float(cap(n,prob,r+1)-mu)])
    table('exact','coupling modules p joint_miss mean log2mean numerator denominator',rows)
    table('monte_carlo','modules coupling histories median p99 mean maximum',sims)
    table('priced','modules p read_price mean marginal',cost)
    print('Exact moments, small labelled-chain enumeration, prices and simulations checked.')
