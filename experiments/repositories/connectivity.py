"""Stress test only. The graph is measured. The fault model and p=1/7 are hypothetical."""
from pathlib import Path
from collections import Counter
import csv,json,gzip,random,math
from statistics import median
import pandas as pd
D=Path(__file__).resolve().parents[2]/'datasets'/'repositories'
def component(n,edges):
    parent=list(range(n));weight=[1]*n
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    for i,j in edges:
        x,y=root(i),root(j)
        if x==y:continue
        if weight[x]<weight[y]:x,y=y,x
        weight[x]+=weight[y];parent[y]=x
    return max(weight)
def test(g):
    n=g['n'];E=[tuple(x) for x in g['edges']]
    assert len(set(E))==len(E) and all(0<=u<v<n for u,v in E)
    deg=Counter(i for e in E for i in e)
    hub=max(range(n),key=lambda i:deg[i])
    d=deg[hub];rng=random.Random('residual/v1/'+g['snapshot'])
    rng2=random.Random('control/v1/'+g['snapshot'])
    original=[];focused=[];matched=[]
    # Same open edges in all arms. Control protects a fresh uniform d-edge set.
    for trial in range(257):
        live=[e for e in E if rng.randrange(7)==0]
        control=set(rng2.sample(E,d))
        full=component(n,live)
        x=component(n,(e for e in live if hub not in e))
        y=component(n,(e for e in live if e not in control))
        assert x<=full and y<=full
        original.append(full);focused.append(x);matched.append(y)
    return dict(panel=g['panel'],repo=g['repo'],snapshot=g['snapshot'],modules=n,edges=len(E),degree=d,star_floor_log2=1+d*math.log2(8/7),
                baseline=median(original),hub=median(focused),control=median(matched),
                mean_hub_reduction=(sum(original)-sum(focused))/257,
                mean_control_reduction=(sum(original)-sum(matched))/257,
                win=sum(x<y for x,y in zip(focused,matched)),tie=sum(x==y for x,y in zip(focused,matched)))
if __name__=='__main__':
    graphs=json.loads(gzip.decompress((D/'data/networks.json.gz').read_bytes()))
    assert len(graphs)==233
    for panel in ['features','data']:
        check={r['snapshot']:r for r in csv.DictReader(open(D/panel/'graphs.csv'))}
        assert set(check)=={g['snapshot'] for g in graphs if g['panel']==panel}
        for g in graphs:
            if g['panel']==panel:
                r=check[g['snapshot']]; assert g['n']==int(r['n']) and g['arcs']==int(r['edges'])
    t=pd.DataFrame([test(g) for g in graphs])
    t.to_csv(D/'results/connectivity.csv',index=False)
    rows=[]
    for group,z in [('combined',t),*t.groupby('panel')]:
        m=z.mean_hub_reduction-z.mean_control_reduction
        p=z.assign(diff=m).groupby('repo')['diff'].mean()
        rows.append([group,len(z),len(p),z.modules.median(),z.degree.median(),z.baseline.median(),z.hub.median(),z.control.median(),z.mean_hub_reduction.mean(),z.mean_control_reduction.mean(),(m>0).sum(),(m==0).sum(),(p>0).sum(),p.mean()])
    s=pd.DataFrame(rows,columns='group snapshots projects med_n med_deg med_baseline med_hub med_control mean_hub_drop mean_control_drop wins ties project_wins mean_project_gap'.split())
    print(s.to_string(index=False))
    s.to_csv(D/'results/connectivity_summary.csv',index=False)
