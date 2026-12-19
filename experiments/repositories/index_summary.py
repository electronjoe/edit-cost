"""Summarize the paired workspace intervention, weighting tasks equally."""
from pathlib import Path
import pandas as pd,numpy as np
D=Path(__file__).resolve().parents[2]/'datasets'/'repositories'
O=D/'results'
z=pd.read_csv(O/'workspaces.csv')
assert len(z)==489*32*2 and (z.groupby(['instance_id','factor']).replicate.nunique()==32).all()
assert (z.new_rank==1+z.intruders+z.home_ahead).all()
rows=[]
for group,d in z.groupby('panel'):
    frame=pd.read_csv(D/group/'tasks.csv').merge(pd.read_csv(D/group/'graphs.csv'))
    check=frame.query('gold_mapped==1 and gold_files==1').set_index('instance_id')
    assert set(check.index)==set(d.instance_id) and (d.base_rank==d.instance_id.map(check.gold_first)).all()
    for fac in [1,2,4]:
        u=d[d.factor==max(fac,2)]
        base=u.base_rank
        x=base if fac==1 else u.new_rank
        decoy=0 if fac==1 else u.intruders.mean()
        agg=pd.DataFrame(dict(id=u.instance_id,delta=x-base,ratio=np.log(x/base),repo=u.repo))
        p=agg.groupby('repo').delta.mean()
        rows.append([group,fac,u.instance_id.nunique(),len(p),x.mean(),x.median(),(x==1).mean(),(x<=5).mean(),np.quantile(x,.95),decoy,(x-base).mean()-decoy,(x>base).mean(),(x<base).mean(),np.exp(agg.ratio.mean()),p.mean(),(p>0).sum()])
out=pd.DataFrame(rows,columns='panel factor tasks repos mean median first top5 p95 intruders reweight worse better geometric_ratio macro_delta positive_repos'.split())
out.to_csv(O/'index_summary.csv',index=False)
print(out.round(4).to_string(index=False))
# Project sensitivity and source of rank changes.
u=z.query('factor==4').copy()
u['delta']=u.new_rank-u.base_rank
u['top5_old']=u.base_rank<=5
u['top5_new']=u.new_rank<=5
v=u.groupby(['panel','repo']).agg(tasks=('instance_id','nunique'),orig=('base_rank','mean'),quad=('new_rank','mean'),change=('delta','mean'),initial_hit=('top5_old','mean'),quad_hit=('top5_new','mean'))
v.to_csv(O/'index_by_repo.csv')
a=u.query('panel=="features" and repo!="conan-io/conan"')
print('Without Conan:',a.instance_id.nunique(),a.base_rank.median(),a.new_rank.median(),a.top5_old.mean(),a.top5_new.mean())
