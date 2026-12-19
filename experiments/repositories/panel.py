"""Fixed analysis of the public paired panels. Needs numpy and pandas.
Regenerate in a fresh output directory to compare numerical results."""
from pathlib import Path
import numpy as np,pandas as pd, math,collections
D=Path(__file__).resolve().parents[2]/'datasets'/'repositories'/'data'
OUT=D.parent/'results'
OUT.mkdir(exist_ok=True)
def load(s=''):
    tasks=pd.read_csv(D/(s+'tasks.csv'),dtype={'version':str})
    trials=pd.read_csv(D/(s+'trials.csv'))
    assert not trials.duplicated(['model','instance_id']).any() and (trials.groupby('model').size()==len(tasks)).all()
    assert len(trials)==11*len(tasks) and trials.resolved.isin([0,1]).all() and (trials.api_calls>=0).all()
    trial=trials.assign(lc=np.log1p(trials.api_calls)).groupby('instance_id').agg(calls=('api_calls','mean'),logcalls=('lc','mean'),pct=('resolved','mean'),cost=('cost','mean')).reset_index()
    frame=tasks.merge(trial,validate='one_to_one')
    assert len(frame)==len(tasks)
    if not s:frame=frame.merge(pd.read_csv(D/'graphs.csv'),validate='one_to_one')
    print(s,len(frame),frame.repo.nunique(),len(trials),int(trials.api_calls.sum()),int(trials.resolved.sum()),float(trials.api_calls.mean()))
    return frame,trials
v,t=load();m,tm=load('multilingual_')
print('Primary metrics are log(1+calls) and per-task acceptance. All models are pooled with equal weight.')
def design(f,names):
    return np.stack([np.ones(len(f))]+[np.log1p(f[n].values) if n!='margin' else f[n].values for n in names],axis=1)
def ols(x,y):return np.linalg.lstsq(x,y,rcond=None)[0]
def score(y,p,repo):
    err=y-p
    return [np.sqrt(np.mean(err**2)),abs(err).mean(),np.sqrt(pd.Series(err**2).groupby(repo).mean().mean()),1-np.sum(err**2)/np.sum((y-np.mean(y))**2)]
def evaluate(ds,f,variants,train=None):
    results=[];preds=f[['instance_id','repo','logcalls','pct']].copy()
    for name,features in variants.items():
        x=design(f,features)
        for yname in ['logcalls','pct']:
            y=f[yname].values
            if train is None:
                p=np.empty(len(y))
                for r in f.repo.unique():
                    mask=(f.repo==r).values
                    p[mask]=x[mask]@ols(x[~mask],y[~mask])
            else:p=x@ols(design(train,features),train[yname].values)
            if yname=='pct':p=p.clip(0,1)
            results.append([ds,name,yname,*score(y,p,f.repo.to_numpy())])
            preds[name+'_'+yname]=p
    preds.to_csv(OUT/(ds+'_predictions.csv'),index=False)
    return results
base=['problem_words','n'];search=base+['near','margin'];graph=['top_in','top_out','top_dependencies','top_dependents']
edit=['problem_words','gold_files','gold_churn','gold_hunks']
shared={'flat':[],'words':['problem_words'],'diff':edit,'files':['problem_words','gold_files'],'volume':['problem_words','gold_churn'],'volume_files':['problem_words','gold_churn','gold_files']}
variants={**shared,'size':['n'],'lines':['loc'],'base':base,'search':search,'search_graph':search+graph,
    'oracle_location':base+['gold_first'],'oracle_plus_graph':base+['gold_first','gold_neighbours','gold_dependencies','gold_dependents'],
    'oracle_diff':base+edit[1:],'oracle_full':base+edit[1:]+['gold_first','gold_last','gold_neighbours','gold_dependencies','gold_dependents']}
res=evaluate('verified',v,variants)+evaluate('multilingual',m,shared)+evaluate('transfer',m,shared,v)
ev=pd.DataFrame(res,columns=['data','approach','outcome','rmse','mae','macro_rmse','r2']);ev.to_csv(OUT/'prediction.csv',index=False)
print(ev[ev.outcome=='logcalls'].round(4).to_string(index=False))
print(ev[ev.outcome=='pct'][['data','approach','rmse','macro_rmse']].round(4).to_string(index=False))
# Fixed effects using within-group demeaning. Equal task weight. Cluster bootstrap
# resamples repositories, preserving group-level demeaning, by adding X'X and X'Y.
def effect(label,f,groups,xs):
    y=['logcalls','pct']
    z=pd.DataFrame({**xs,**{k:f[k] for k in y}},index=f.index)
    assert np.isfinite(z.to_numpy()).all()
    w=z-z.groupby([f[k] for k in groups]).transform('mean')
    n=len(xs);total=[]
    for r in f.repo.unique():
        x=w[f.repo==r].values
        total.append(x[:,:n].T@x)
    total=np.array(total)
    def fit(a):
        u=a[...,:n];v=a[...,n:]
        return np.linalg.pinv(u, rcond=1.e-10)@v
    point=fit(total.sum(0))
    drop=fit(total.sum(0)-total)
    rng=np.random.default_rng(219024)
    mult=rng.multinomial(len(total),np.ones(len(total))/len(total),size=6000)
    boot=fit(np.tensordot(mult,total,axes=1))
    lo,hi=np.percentile(boot,[2.5,97.5],axis=0)
    info=[]
    for i,k in enumerate(xs):
        for j,o in enumerate(y):
            info.append([label,len(f),len(total),f.groupby(groups).ngroups,k,o,point[i,j],lo[i,j],hi[i,j],drop[:,i,j].min(),drop[:,i,j].max()])
    return info
def compare(label,f,groups):
    f=f.copy();out=[]
    out+=effect(label+'_dispersion',f,groups,{'multi':(f.gold_files>1).astype(float),'volume':np.log2(1+f.gold_churn),'length':np.log2(1+f.problem_words)})
    out+=effect(label+'_spread',f,groups,{'multi':(f.gold_files>1).astype(float),'volume':np.log2(1+f.gold_churn),'length':np.log2(1+f.problem_words),'hunks':np.log2(f.gold_hunks.clip(lower=1))})
    return out
small=v[(v.gold_files==1)&(v.gold_hunks==1)&(v.gold_mapped==1)].copy()
effects=compare('verified',v,['snapshot'])+compare('multilingual',m,['repo'])
for name,f in [('narrow',small),('mapped',v[(v.gold_mapped==v.gold_files)&(v.gold_mapped>0)]),('exact',v[(v.gold_mapped>0)&(v.at_base==1)])]:
    aa={'rank':np.log2(f.gold_first),'volume':np.log2(1+f.gold_churn),'length':np.log2(1+f.problem_words)}
    if name!='narrow':aa.update(files=np.log2(f.gold_files),hunks=np.log2(f.gold_hunks.clip(lower=1)))
    effects+=effect(name,f,['snapshot'] if name!='exact' else ['repo'],aa)
    effects+=effect(name+'_graph',f,['snapshot'] if name!='exact' else ['repo'],{**aa,'dependents':np.log2(f.gold_dependents),'dependencies':np.log2(f.gold_dependencies),'neighbours':np.log2(1+f.gold_neighbours)})
e=pd.DataFrame(effects,columns=['contrast','tasks','projects','groups','feature','outcome','beta','lower','upper','drop_min','drop_max'])
e.to_csv(OUT/'associations.csv',index=False)
print(e[(e.feature.isin(['multi','rank','dependents','hunks']))&(e.outcome=='logcalls')].round(4).to_string(index=False))
print(e[(e.feature.isin(['multi','rank','hunks']))&(e.outcome=='pct')].round(4).to_string(index=False))
stats=[]
for name,f in [('verified',v),('multilingual',m)]:
    for typ,z in [('one-file vs several',(f.gold_files>1).astype(int)),('hunks',np.minimum(4,f.gold_hunks))]:
        for c,ff in f.groupby(z):
            stats.append([name,typ,c,len(ff),ff.calls.mean(),ff.pct.mean(),np.expm1(ff.logcalls.mean()),ff.gold_churn.median()])
for i,f in small.groupby(pd.cut(small.gold_first,bins=[0,1,5,100000],labels=['1','2–5','6+']),observed=True):
    stats.append(['narrow','rank',i,len(f),f.calls.mean(),f.pct.mean(),np.expm1(f.logcalls.mean()),f.gold_churn.median()])
s=pd.DataFrame(stats,columns=['dataset','contrast','value','tasks','mean_calls','resolution','geom_shifted','median_churn'])
s.to_csv(OUT/'groups.csv',index=False);print(s.round(4).to_string(index=False))
print('Source trees, parsed modules, syntax fallbacks, matched',v.snapshot.nunique(),v.drop_duplicates('snapshot').n.sum(),v.drop_duplicates('snapshot').syntax_errors.sum(),(v.gold_mapped==v.gold_files).sum())
