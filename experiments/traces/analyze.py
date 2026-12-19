"""Numerical replay from the numeric trial table. No network access."""
from pathlib import Path
import numpy as np,pandas as pd
D=Path(__file__).resolve().parents[2]/'datasets'/'traces'
DATA=D.parent/'repositories'/'data'
r=pd.read_csv(D/'runs.csv')
assert len(r)==2000 and r.groupby('instance_id').size().eq(4).all() and not r.duplicated(['instance_id','model']).any()
assert not (r.anchor>=r.first_edit).any() and not (r.strict_anchor<r.anchor).any()
assert r[['unpaired','late','undefined','dup']].sum().sum()==0
for k in ['hunks','files']:
    assert (r['seen_'+k]<=r['eligible_'+k]).all()
    assert (r['eligible_'+k]<=r['gold_'+k]).all()
r['time_ok']=r.recorded_turns==r.api_calls
g=pd.read_csv(DATA/'graphs.csv')
s=pd.read_csv(DATA/'tasks.csv')[['instance_id','problem_words','gold_churn','difficulty']]
r=r.merge(g[['instance_id','snapshot','gold_first','gold_mapped']],validate='many_to_one').merge(s,validate='many_to_one')
print('models',r.groupby(['model','version']).agg(calls=('api_calls','sum'),trials=('model','size'),submitted=('submitted','sum'),matched_turns=('time_ok','sum'),accepted=('resolved','sum')))
print('status',r[['unused','nonstandard','api_calls','actions','target_edits']].sum().to_dict())
print('edit signature vs final path\n',pd.crosstab(r.first_edit.notna(),r.target_final))
print('Any reference, all-file, all-region evidence and third-party control')
single=(r.gold_files==1)&(r.gold_hunks==1)&(r.gold_mapped==1)
multi=(r.gold_files>1)
regions=(r.gold_hunks>1)&(r.eligible_hunks==r.gold_hunks)
complete=(r.gold_files==r.eligible_files)
def summary(label,d):
    return {'group':str(label),'tasks':d.instance_id.nunique(),'attempts':len(d),'accepted':d.resolved.sum(),'mean_calls':d.api_calls.mean(),
            'median_calls':d.api_calls.median(),'early_by_5':d.anchor.le(5).sum(),'early_by_10':d.anchor.le(10).sum(),
            'accepted_40':((d.api_calls<=40)&(d.resolved==1)).sum(),
            'median_anchor':d.anchor.median() if d.anchor.count() else None,'median_edit':d.first_edit.median() if d.first_edit.count() else None,
            'issue':d.issue.sum(),'final_path':d.target_final.sum(),**{k:d[k].count() for k in ('target_named','anchor','strict_anchor','anchor_at_any','anchor_control','anchor_all','anchor_files','strict_all','strict_files','first_edit','first_successful_edit','post_probe','post_runner','post_loud','post_specific','post_named','first_after_loud','first_after_specific','first_after_named','first_after_assert_fail','first_after_assert_pass','retry_pass','retry_edit','post_explicit_pass','probe_fix','repeat_fixed','repeat_failed')}}
groups={'all':r,'all_eligible':r[complete],'any_eligible':r[r.eligible_hunks>0],'multi_file':r[multi],'multi_file_eligible':r[multi&complete],
'multi_region_eligible':r[regions],'eligible_hunks':r[r.eligible_hunks==r.gold_hunks],'time_ok':r[r.time_ok],'one_file_one_hunk':r[single]}
for cond,frame in [('multi_file',r[multi&complete]),('multi_region',r[regions])]:
    col='anchor_files' if cond=='multi_file' else 'anchor_all'
    for level,mask in [('all',frame[col].notna()),('some',frame[col].isna()&frame.anchor.notna()),('none',frame.anchor.isna())]:
        groups[cond+'_'+level]=frame[mask]
for name in ['first_assert_pass','first_assert_fail','post_runner','post_specific','post_explicit_pass','repeat_fixed','post_named']:
    groups[name]=r[r[name].notna()]
for label,d in r.groupby('model'):groups['model_'+label]=d
for label,d in r.groupby('difficulty'):groups['difficulty_'+label]=d
for label,d in r[single].groupby(pd.cut(r.loc[single,'gold_first'],[0,1,5,100000],labels=['first','2_5','6+']),observed=True):groups['narrow_rank_'+str(label)]=d
for label,d in r.groupby(pd.cut(r.anchor.fillna(99999),[0,5,10,25,90000,100000],labels=['1_5','6_10','11_25','later','absent']),observed=True):groups['anchor_'+str(label)]=d
for x in ['first_assert_pass','first_assert_fail']:
    d=r[r[x].notna()]
    for label,z in d.groupby('model'):groups[x+'_'+label]=z
groups.update({'edit_seen':r[r.first_edit.notna()],'confirmed_edit':r[r.first_edit.notna()&r.explicit_diff.notna()],'feedback':r[r.first_assert_pass.notna()|r.first_assert_fail.notna()]})
a=pd.DataFrame([summary(k,d) for k,d in groups.items()])
a.to_csv(D/'summary.csv',index=False)
print(a.loc[:15,['group','attempts','accepted','early_by_5','anchor','anchor_at_any','anchor_control','strict_anchor','anchor_all','anchor_files','strict_all','strict_files']].to_string(index=False))
print(a[a.group.str.contains('narrow_rank|^first_assert_(?:pass|fail)$|^post_explicit_pass$|^repeat_fixed$')][['group','attempts','accepted','early_by_5','median_anchor','median_edit','first_after_assert_pass','first_after_assert_fail','repeat_fixed']].to_string(index=False))
def estimate(z,features,outcomes,groups,tag):
    # Remove task/snapshot fixed effects within each unit, then include model dummies.
    x=pd.DataFrame(features,index=z.index).astype(float)
    m=pd.get_dummies(z.model,dtype=float,drop_first=True)
    y=pd.DataFrame(outcomes,index=z.index).astype(float)
    v=pd.concat([x,m,y],axis=1)
    v=v-v.groupby(z[groups]).transform('mean')
    assert np.isfinite(v).all().all()
    p=x.shape[1]+m.shape[1]
    byrepo=np.stack([w.values[:,:p].T@w.values for _,w in v.groupby(z.repo)])
    def fit(H):return np.linalg.pinv(H[...,:p],rcond=1e-10)@H[...,p:]
    b=fit(byrepo.sum(0));drop=fit(byrepo.sum(0)-byrepo)
    rng=np.random.default_rng(801131)
    draws=rng.multinomial(len(byrepo),np.ones(len(byrepo))/len(byrepo),4000)
    bstar=fit(np.tensordot(draws,byrepo,axes=1))
    ci=np.percentile(bstar,[2.5,97.5],axis=0)
    for i,k in enumerate(x):
        varying=x[k].groupby(z[groups]).nunique().gt(1).sum()
        for j,o in enumerate(y):
            effects.append([tag,groups,k,o,len(byrepo),len(z),z.instance_id.nunique(),varying,b[i,j],ci[0,i,j],ci[1,i,j],drop[:,i,j].min(),drop[:,i,j].max()])
def outcomes(d):
    return {'accepted':d.resolved,'log_calls':np.log1p(d.api_calls),'accepted40':(d.resolved==1)&(d.api_calls<=40),
            'accepted60':(d.resolved==1)&(d.api_calls<=60),'accepted20':(d.resolved==1)&(d.api_calls<=20),
            'edit_by_15':d.first_edit.le(15),'edit_by_25':d.first_edit.le(25)}
effects=[]
for tag,d in [('all',r),('narrow',r[single]),('time_ok',r[r.time_ok]),('early_open',r[(r.api_calls>5)&~r.first_edit.le(5)&(r.issue==0)&r.time_ok]),('no_prompt',r[(r.issue==0)&(r.eligible_hunks>0)])]:
    for hit in ['anchor','strict_anchor','anchor_control']:
        estimate(d,{hit+'_5':d[hit].le(5)},outcomes(d),'instance_id',tag)
    estimate(d,{'anchor_10':d.anchor.le(10)},outcomes(d),'instance_id',tag)
for tag,d in [('files',r[multi&complete]),('regions',r[regions])]:
    for prefix in ['anchor','strict']:
        col=prefix+('_files' if tag=='files' else '_all')
        estimate(d,{col:d[col].notna()},outcomes(d),'instance_id',tag)
d=r[single]
estimate(d,{'rank':np.log2(d.gold_first),'volume':np.log2(1+d.gold_churn),'words':np.log2(1+d.problem_words)},
    {'anchor_5':d.anchor.le(5),'strict_anchor_5':d.strict_anchor.le(5),'control_5':d.anchor_control.le(5),**outcomes(d)},'snapshot','narrow_rank')
f=r[r.first_assert_pass.notna()|r.first_assert_fail.notna()].copy()
f['fail']=f.first_assert_fail.notna()
f['rewrite']=f.first_after_assert_pass.notna()|f.first_after_assert_fail.notna()
f['fast']=((f.first_after_assert_pass-f.first_assert_pass)<=5)|((f.first_after_assert_fail-f.first_assert_fail)<=5)
for group in ['snapshot','instance_id']:
    estimate(f,{'failed':f.fail},{'later_edit':f.rewrite,'edit_next5':f.fast,'accepted':f.resolved},group,'feedback_'+group)
e=pd.DataFrame(effects,columns='analysis group variable outcome repos attempts tasks varying_groups estimate low high drop_min drop_max'.split())
e.to_csv(D/'effects.csv',index=False)
print(e[(e.analysis.isin(['all','files','regions','feedback_snapshot','feedback_instance_id','narrow_rank']))&(e.variable.isin(['anchor_5','anchor_files','anchor_all','failed','rank']))&e.outcome.isin(['anchor_5','accepted','accepted40','edit_by_15','later_edit','edit_next5'])].round(4).to_string(index=False))
# Prespecified seed for a post hoc spot check of commands (review labels
# assigned manually after sampling, without reading acceptance labels).
import random
rng=random.Random(91827)
audit=[]
for name,sample,labels,event in [
    ('strict_positive',r[r.strict_anchor.notna()],['lookup']*20,'strict_anchor'),
    ('broad_negative',r[r.anchor.isna()&(r.eligible_hunks>0)],['target_lookup' if i in (1,7,8,11,12,13,16,18) else 'no_target_lookup_seen' for i in range(20)],'first_edit'),
    ('later_edit',r[r.first_after_assert_fail.notna()],['prepared_script' if i in (2,3,4,5,6,10,11,15,16,17,18) else 'restore' if i==1 else 'edit_command' for i in range(20)],'first_after_assert_fail')]:
    for order,(i,lab) in enumerate(zip(rng.sample(list(sample.index),20),labels)):
        z=sample.loc[i];audit.append([name,order,z.instance_id,z.model,z[event],lab])
pd.DataFrame(audit,columns=['sample','order','instance_id','model','turn','manual_label']).to_csv(D/'audit_sample.csv',index=False)
r['strict_5']=r.strict_anchor.le(5)
r['later_edit']=r.first_after_assert_fail.notna()|r.first_after_assert_pass.notna()
r['full']=r.strict_all.notna()
r['runner_label']=np.select([r.first_assert_fail.notna(),r.first_assert_pass.notna()],['fail','pass'],'unclassified')
r['size']=np.select([r.gold_hunks==1,r.gold_files==1],['one_region','multiple_one_file'],'multiple_files')
r['edited15']=r.first_edit.le(15)
r['edit_delay']=r.first_edit-r.strict_anchor
r['post_edit_turns']=r.recorded_turns-r.first_edit
r['resolution40']=(r.api_calls<=40)&(r.resolved==1)
def detail(d):
    return pd.Series(dict(attempts=len(d),distinct_tasks=d.instance_id.nunique(),accepted=d.resolved.sum(),
      accepted40=d.resolution40.sum(),steps_mean=d.api_calls.mean(),steps_median=d.api_calls.median(),
      strict_5=d.strict_5.sum(),strict_exposure=d.strict_anchor.count(),strict_all=d.full.sum(),
      strict_files=d.strict_files.count(),target_edits_15=d.edited15.sum(),subsequent_edit_sigs=d.later_edit.sum(),
      median_edit_delay=d.edit_delay.median() if d.edit_delay.count() else None,median_turns_after_edit=d.post_edit_turns.median() if d.post_edit_turns.count() else None))
combined=[]
for factor in [[],['size'],['strict_5'],['runner_label'],['size','strict_5'],['size','runner_label'],['model','runner_label'],['difficulty']]:
    if not factor:combined.append({'stratum':'all',**detail(r).to_dict()});continue
    for name,d in r.groupby(factor):
        combined.append({'stratum':'+'.join(factor),'value':'+'.join(map(str,name)),**detail(d).to_dict()})
pd.DataFrame(combined).to_csv(D/'stages.csv',index=False)
