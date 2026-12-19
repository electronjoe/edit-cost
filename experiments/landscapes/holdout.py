"""Hold out each side of each binary implementation group in turn.
Use the observed behavior on the other side only to rank and decode failures.
No world model or planner is used in this experiment."""
from pathlib import Path
from collections import Counter,defaultdict
from statistics import mean
import csv,json
from priority import priority
from codec import fit,encode,decode
D=Path(__file__).resolve().parents[2]/'datasets'/'landscapes'
def outcomes(train, test, labels, method):
    c=Counter(j for r in train for j in r)
    if method=='baseline':order=labels
    if method=='rare':order=sorted(labels,key=lambda j:c[j])
    if method=='common':order=sorted(labels,key=lambda j:-c[j])
    if method=='peel':
        seen=priority(train)['priority']
        if seen is None:seen=sorted(labels,key=lambda j:c[j])
        order=seen+[j for j in labels if j not in seen]
    rank={j:i for i,j in enumerate(order)}
    assert len(rank)==len(labels)
    pick=lambda r:min(r,key=rank.__getitem__)
    decode=defaultdict(set)
    for r in train:decode[pick(r)].add(r)
    out=Counter()
    known=set(train)
    for r in test:
        out['n']+=1
        out['known']+=r in known
        pred=decode[pick(r)]
        if len(pred)!=1:out['fallback']+=1
        elif r in pred:out['exact']+=1
        else:out['wrong']+=1
    assert out['wrong']+out['exact']+out['fallback']==len(test)
    assert out['exact']<=out['known'] and out['wrong']<=len(test)-out['known']
    return out
modes=['baseline','common','rare','peel']
keys=['n','known','exact','wrong','fallback']
packets=[];rows=[];raw=defaultdict(Counter);full=defaultdict(list)
for x in json.loads((D/'observations.json').read_text()):
    if not x['primary']:continue
    F={i:tuple(r) for i,r in enumerate(x['failures']) if r and r[0]>=0}
    assert all(tuple(sorted(r))==r for r in F.values())
    for bit in range(len(x['groups'])):
        for side in (0,1):
            train=[r for i,r in F.items() if (i>>bit)&1!=side]
            test=[r for i,r in F.items() if (i>>bit)&1==side]
            book=fit(train)
            packet=encode(book,test)
            assert decode(book,packet)==[list(r) for r in test]
            count=sum(w[0]=='one' for w in packet['reports'])
            sent=sum(1 if w[0]=='one' else len(w[1]) for w in packet['reports'])
            packets.append([x['task'],bit,side,len(test),count,sum(map(len,test)),sent])
            for mode in modes:
                cnt=outcomes(train,test,list(range(x['inputs'])),mode)
                rows.append([x['task'],bit,side,mode]+[cnt[k] for k in keys])
                raw[x['task'],mode].update(cnt)
                if mode=='baseline':
                    full[x['task']].extend(test)
    assert len(full[x['task']])==len(F)*len(x['groups'])
def write(filename,fields,rows):
    with (D/filename).open('w') as f:
        w=csv.writer(f);w.writerow(fields);w.writerows(rows)
write('holdout.csv',['task','held_group','held_side','order']+keys,rows)
agg=[]
for mode in modes:
    sub=[v for (k,m),v in raw.items() if m==mode]
    assert len(sub)==16 and all(v['n'] for v in sub)
    pooled=sum(sub,Counter())
    agg.append([mode]+[pooled[k] for k in keys]+[mean(v[k]/v['n'] for v in sub) for k in keys[1:]])
    print(agg[-1])
write('holdout_summary.csv',['order']+keys+['macro_'+k for k in keys[1:]],agg)
write('codec.csv',['task','held_group','held_side','n','short','original_ids','sent_ids'],packets)
print('Total and single-ID transmissions, original and sent IDs',*[sum(t[k] for t in packets) for k in range(3,7)])
for col in (4,6):
    print('Mean task fraction',mean(sum(t[col] for t in packets if t[0]==x)/sum(t[col-1] for t in packets if t[0]==x) for x in full))
