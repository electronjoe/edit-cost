"""Retrospective analysis of the released FeatBench panel and model form tests.
A trial is one published attempt. A task, with equal weight across all four
configurations, is the unit of modeling. Natural logs unless stated otherwise."""
import pandas as pd,numpy as np
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]/'datasets'/'repositories'
D=ROOT/'features';O=ROOT/'results';O.mkdir(exist_ok=True)
f=pd.read_csv(D/'tasks.csv');t=pd.read_csv(D/'trials.csv')
assert not t.duplicated(['agent','model','instance_id']).any() and len(f)==156
ft=t.query('agent=="trae-agent"').copy().merge(f,on='instance_id')
ft['logtokens']=np.log(ft.total_tokens)
ft['file_band']=ft.gold_files.clip(upper=3)
ft['py_count']=ft.gold_paths.map(lambda z:sum(x.endswith('.py') for x in z.split('|')))
ft['python_band']=ft.py_count.clip(upper=3)
assert ft.groupby('instance_id').size().eq(4).all()
assert ft.resolved.eq((ft.feature_pass==1)&(ft.regression_pass==1)).all()
assert ft.loc[ft.total_tokens.isna(),'resolved'].sum()==0
def row(name,d):
    ok=d.feature_pass==1
    return [name,d.instance_id.nunique(),len(d),d.total_tokens.count(),d.total_tokens.median(),d.resolved.sum(),ok.sum(),(ok&(d.regression_pass==0)).sum(),d.gold_churn.median(),d.p2p_expected.median()]
no_conan=ft[ft.repo!='conan-io/conan']
unflag=ft[(ft.error+ft.retest_error+ft.retest_note)==0]
stable=ft[ft.p2p_same_suite==1]
complete=ft[ft.f2p_common_expected.notna()]
common_f=complete.f2p_common_passed==complete.f2p_common_expected
common_r=complete.p2p_common_passed==complete.p2p_common_expected
assert (common_f.sum(),(common_f&~common_r).sum(),(common_f&common_r).sum())==(262,123,139)
stats=[row('all',ft),row('no_conan',no_conan),row('unflagged',unflag),row('all_identical_regression_sets',stable),row('exclude_any_shared_miss',ft[ft.p2p_shared_missed==0]),row('strict',ft[(ft.p2p_shared_missed==0)&(ft.p2p_same_suite==1)&(ft.error+ft.retest_error+ft.retest_note==0)])]
for label,g in [('all',ft),('nonconan',no_conan),('unflagged',unflag)]:
    for var in ['file_band','python_band','model']:
        stats.extend([row(label+'_'+var+'_'+str(i),a) for i,a in g.groupby(var)])
out=pd.DataFrame(stats,columns=['group','tasks','attempts','reported','median_tokens','accepted','feature_passed','missed_preservation','median_churn','median_regression_tests'])
out.to_csv(O/'feature_rates.csv',index=False)
print(out.head(18).to_string(index=False))
s=ft.groupby('instance_id').agg(ntok=('total_tokens','count'),tokens=('logtokens','mean'),success=('resolved','mean'),feature=('feature_pass','mean'),noncode=('py_count','first')).reset_index()
s=f.merge(s).merge(pd.read_csv(D/'graphs.csv'));assert len(s)==156
print('Graphs',s.snapshot.nunique(),s.n.sum(),s.syntax_errors.sum(),s.n.min(),s.n.max(),'mapped',sum(s.gold_mapped==s.gold_files))
v=pd.read_csv(ROOT/'data/tasks.csv').merge(pd.read_csv(ROOT/'data/graphs.csv'))
tr=pd.read_csv(ROOT/'data/trials.csv')
v=v.merge(tr.assign(tokens=np.log1p(tr.api_calls)).groupby('instance_id').agg(tokens=('tokens','mean'),success=('resolved','mean')).reset_index())
def models(d,y,ds,results):
    # Shape comparisons use same predictors and one fitted slope for size.
    specs={'flat':[], 'words':['problem_words'],'size_exp':['n!'],'size_power':['n'],'size_root':['n^'],'lines_exp':['loc!'],'lines_power':['loc'],'base_exp':['problem_words','n!'],'base_power':['problem_words','n'],'base_root':['problem_words','n^'],'focus':['problem_words','n','near','margin!','top_in','top_out','top_dependencies','top_dependents'],'lexical':['problem_words','n','rare','rare_files'],'spread':['problem_words','gold_files'],'churn':['problem_words','gold_churn'],'churn_spread':['problem_words','gold_files','gold_churn'],'diff':['problem_words','gold_files','gold_churn','gold_hunks'],'diff_graph':['problem_words','n','gold_files','gold_churn','gold_hunks','gold_first','gold_last','gold_neighbours','gold_dependencies','gold_dependents']}
    Y=d[y].values
    def col(k):
        if k.endswith('!'):return d[k[:-1]].values
        if k.endswith('^'):return np.sqrt(d[k[:-1]].values)
        return np.log1p(d[k].values)
    pr=d[['instance_id','repo',y]].copy()
    for name,vars in specs.items():
        X=np.stack([np.ones(len(d))]+[col(k) for k in vars],axis=1)
        pred=np.zeros(len(d))
        for key in d.repo.unique():
            mask=d.repo.eq(key).values
            pred[mask]=X[mask]@np.linalg.lstsq(X[~mask],Y[~mask],rcond=None)[0]
        if y=='success':pred=pred.clip(0,1)
        pr[name]=pred
        se=(Y-pred)**2
        results.append([ds,y,name,len(Y),len(d.repo.unique()),np.sqrt(se.mean()),np.sqrt(pd.Series(se).groupby(d.repo.to_numpy()).mean().mean()),abs(Y-pred).mean(),1-se.sum()/np.sum((Y-Y.mean())**2)])
    metric="log1p_calls" if ds=="repair" and y=="tokens" else y
    pr.rename(columns={y:metric}).to_csv(O/(ds+"_"+metric+"_forms.csv"),index=False)
def fit(data,y,cols,tag,group,effects):
    xy=pd.DataFrame({**{name:arr for name,arr in cols.items()},'y':data[y]})
    wt=xy-xy.groupby(data[group]).transform('mean')
    contrib=[]
    for r,b in wt.groupby(data.repo):
        z=b.values
        contrib.append(z[:,:-1].T@z)
    c=np.array(contrib)
    def coef(a):
        return (np.linalg.pinv(a[...,:-1],rcond=1e-10)@a[...,[-1]]).squeeze(-1)
    point=coef(c.sum(0))
    drop=coef(c.sum(0)-c)
    rng=np.random.default_rng(9192026)
    counts=rng.multinomial(len(c),np.ones(len(c))/len(c),size=6000)
    bs=coef(np.tensordot(counts,c,axes=1))
    low,high=np.percentile(bs,[2.5,97.5],axis=0)
    for i,k in enumerate(cols):
        effects.append([tag,len(data),len(c),y,k,point[i],low[i],high[i],drop[:,i].min(),drop[:,i].max()])
effects=[];results=[]
for d,y,ds in [(s[s.ntok==4],'tokens','feature'),(s,'success','feature'),(v,'tokens','repair'),(v,'success','repair')]:
    if ds=='repair' and y=='tokens': print('Repair "tokens" field denotes log(1 + calls) only')
    models(d,y,ds,results)
    group='repo' if ds=='feature' else 'snapshot'
    for tag,a in [('primary',d),('trim',d[(d.repo!='conan-io/conan')&(d.gold_missing_diffs==0)])] if ds=='feature' else [('primary',d)]:
        base={'log_words':np.log2(1+a.problem_words),'log_churn':np.log2(1+a.gold_churn)}
        fit(a,y,dict(multi=(a.gold_files>1)*1.,**base),ds+tag,group,effects)
        fit(a,y,dict(log_files=np.log2(a.gold_files),**base),ds+tag+'_count',group,effects)
        fit(a,y,dict(log_files=np.log2(a.gold_files),**base,hunks=np.log2(1+a.gold_hunks)),ds+tag+'_hunk',group,effects)
        fit(a,y,dict(anchor_files=np.log2(1+a.rare_files),n_terms=np.log2(1+a.rare),log_words=base['log_words']),ds+tag+'_anchor',group,effects)
f1=pd.DataFrame(results,columns=['data','outcome','model','tasks','repos','rmse','macro_rmse','mae','r2'])
f1['outcome']=np.where((f1.data=='repair')&(f1.outcome=='tokens'),'log1p_calls',f1.outcome)
f1.to_csv(O/'forms.csv',index=False)
f2=pd.DataFrame(effects,columns=['group','tasks','repos','outcome','term','beta','low','high','drop_min','drop_max'])
f2['outcome']=np.where(f2.group.str.startswith('repair')&(f2.outcome=='tokens'),'log1p_calls',f2.outcome)
f2.to_csv(O/'feature_effects.csv',index=False)
print(f1[f1.outcome!='success'].pivot(index='model',columns='data',values=['rmse','macro_rmse']).round(4))
print(f2[(f2.term.isin(['multi','log_files','anchor_files']))].round(4).to_string(index=False))
# Check the direction of the fitted slopes. "size_exp" is unconstrained.
checks=[]
for ds,d in [('feature',s[s.ntok==4]),('repair',v)]:
    for key in ['n','loc']:
        for form,values in [('exp',d[key]),('power',np.log1p(d[key]))]:
            coeff=np.polyfit(values,d.tokens,1)
            checks.append([ds,form,key,len(d),min(d[key]),max(d[key]),*coeff])
pd.DataFrame(checks,columns=['panel','form','size','tasks','minimum','maximum','slope','intercept']).to_csv(O/'slopes.csv',index=False)
# Additional sensitivity checks. Refit within models. Replace missing counts
# with within-model percentiles as thought experiments, not bounds.
out=[]
def sensitivity(tag,a):
    for h in (0,1):
        rhs=dict(log_files=np.log2(a.gold_files),log_words=np.log2(a.problem_words+1),log_churn=np.log2(a.gold_churn+1))
        if h:rhs.update(log_hunks=np.log2(1+a.gold_hunks))
        fit(a,'logtokens',rhs,tag+('_hunk' if h else ''),'repo',out)
for m,d in ft.groupby('model'):
    sensitivity(m,d.dropna(subset=['logtokens']))
for p in [0.05,0.95]:
    z=ft.copy()
    z.logtokens=z.logtokens.fillna(z.groupby('model').logtokens.transform(lambda v:v.quantile(p)))
    sensitivity('impute_'+str(p),f.merge(z.groupby('instance_id').logtokens.mean().reset_index()))
sens=pd.DataFrame(out,columns=f2.columns)
sens.to_csv(O/'sensitivity.csv',index=False)
print(sens.query('term=="log_files"').round(4).to_string(index=False))
