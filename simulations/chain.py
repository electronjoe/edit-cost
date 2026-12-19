"""No floating point probability subtraction. Compute the full longest-run law
and simulate it independently. Units are clean-path behavior probes.
No physical attempts are made to execute exponentially long test schedules."""
from fractions import Fraction as F
from pathlib import Path
from math import log2
import csv,random
D=Path(__file__).resolve().parents[1]/'datasets'/'chain'
D.mkdir(exist_ok=True)
def exact(N,a,b):
    n=N-1
    den=b**n
    law=[]
    for k in range(1,N+1):
        # Weighted strings of length i avoiding k consecutive open edges.
        # The forbidden suffix on extension starts at the beginning (i=k)
        # or immediately after a closed edge (i>k).
        f=[1]; ak=a**k
        for i in range(1,n+1):
            bad=0 if i<k else (ak if i==k else (b-a)*ak*f[i-k-1])
            f.append(b*f[-1]-bad)
        law.append(f[-1])
    counts=[v-u for u,v in zip([0]+law,law)]
    assert min(counts)>=0 and sum(counts)==den
    tnum=sum(z<<k for k,z in enumerate(counts,1))
    assert tnum==2*den+sum((den-z)<<k for k,z in enumerate(law,1))
    snum=den*(1+N)+sum((N-g)*(2**(g-1))*a**g*b**(n-g) for g in range(1,N))
    if 2*a==b:assert 4*snum==den*(4+4*N+N*(N-1))
    def quant(num,div):
        return next(k for k,z in enumerate(law,1) if div*z>=num*den)
    med=quant(1,2);big=quant(99,100)
    charge=0;mass=0
    for k in range(N,0,-1):
        mass+=counts[k-1];charge+=counts[k-1]<<k
        if 2*charge>=tnum:break
    return dict(N=N,p=a/b,median_width=med,median_tests=2**med,p99_width=big,
                mean_tests=float(F(tnum,den)),log2mean=log2(tnum)-log2(den),
                mean_serial=float(F(snum,den)),mean_num=tnum,serial_num=snum,den=den,
                half_work_threshold=k,history_mass=float(F(mass,den)),test_share=float(F(charge,tnum)))
def sim(N,a,b,trials):
    rng=random.Random(N*51+a)
    hist=[]
    for _ in range(trials):
        L=1;w=1
        for _ in range(N-1):
            w=w+1 if rng.randrange(b)<a else 1
            L=max(L,w)
        hist.append(L)
    hist.sort()
    return dict(N=N,p=a/b,trials=trials,median_width=hist[(trials-1)//2],mean_tests=sum(2**i for i in hist)/trials,max_width=max(hist))
def write(name,rows):
    with open(D/name,'w') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
if __name__=='__main__':
    write('chain_exact.csv',[exact(n,a,4) for a in (1,2,3) for n in [1,2,4,8,16,32,64,128,256,512,1024]])
    write('chain_mc.csv',[sim(n,a,4,30000) for a in (1,2,3) for n in (32,64,128)])
