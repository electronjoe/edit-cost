"""Recompute the two ORACLE-SWE descriptive contrasts from the paper's labels.
No per-task records are assumed. Witness tables illustrate nonidentification."""
from pathlib import Path
import csv
from decimal import Decimal as D
from itertools import groupby
HERE=Path(__file__).resolve().parents[2]/'datasets'/'oracle'

def allocate(available,need):
    take=[]
    for k in available:
        take.append(min(k,need))
        need-=take[-1]
    assert not need
    return take

def make(b,l,t,c,j,q,mono):
    """List counts in B,L,T,C lexicographic bit order, total 1000."""
    i=j+l+t-c if mono else max(0,b-q,j+l+t-1000)
    n=[1000-l-t+i,t-i,l-i,i]
    bc=allocate(n[::-1],b)[::-1]
    cc=[j]+allocate(n[1:],c-j)
    w=[0]*16
    for k,(size,bb,co) in enumerate(zip(n,bc,cc)):
        assert 0<=bb<=size and 0<=co<=size
        w[k*2]=size-max(bb,co)
        w[k*2+1]=max(0,co-bb)
        w[k*2+8]=max(0,bb-co)
        w[k*2+9]=min(bb,co)
    assert sum(w)==1000
    assert [sum(v for a,v in enumerate(w) if a&mask) for mask in (8,4,2,1)]==[b,l,t,c]
    assert w[1]+w[9]==j and sum(w[8:14])<=q
    if mono:assert not sum(w[2:8:2]+w[10:16:2]+w[8:14])
    return w

def write(f,header,rows):
    with (HERE/f).open("w",newline="") as stream:
        z=csv.writer(stream);z.writerow(header);z.writerows(rows)
def main():
    summary=[];witnesses=[];prices=[]
    with (HERE/"arms.csv").open() as stream:raw=list(csv.DictReader(stream))
    for k,rs in groupby(raw,key=lambda r:r["panel"]):
        rs=list(rs)
        assert [r['arm'] for r in rs]==list('BLTC')
        for field in ['success_pct','steps','usd']:
            b,l,t,c=[D(r[field]) for r in rs]
            summary.append([k,field,l-b,c-t,t-b,c-l,c+b-l-t])
        for r in rs:
            s=D(r['success_pct'])
            prices.append([k,r['arm'],round(100*D(r['usd'])/s,5),round(100*D(r['steps'])/s,5)])
        b,l,t,c=[int(D(r['success_pct'])*10) for r in rs]
        for cap,mono in [(1000,False),(100,False),(50,False),(0,False),(0,True)]:
            lower=max(0,c+max(0,b-cap)-l-t)
            upper=c-max(l,t) if mono else min(c,1000-max(l,t))
            for j in range(lower,upper+1):
                counts=make(b,l,t,c,j,cap,mono)
                if j in [lower,upper]:
                    witnesses.append([k,cap,int(mono),j,'min' if j==lower else 'max',*counts])
    write('contrasts.csv',['panel','outcome','L_minus_B','C_minus_T','T_minus_B','C_minus_L','interaction'],summary)
    write('portfolio.csv',['panel','arm','usd_per_resolved','steps_per_resolved'],prices)
    write('witnesses.csv',['panel','loss_cap','monotone','joint_per_1000','endpoint',*[format(j,'04b') for j in range(16)]],witnesses)
    print('ORACLE-SWE marginal contrasts and illustrative coupling checks complete.')
if __name__=='__main__':main()
