"""Finite behavior reconstruction experiment. Uses the measured matrix, stdlib only.
All costs are exact integers in units of one quarter of a full submission.
See README.md for design assumptions and limits.
"""
from collections import defaultdict
from pathlib import Path
import json,statistics,sys,csv
HERE=Path(__file__).resolve().parents[2]/'datasets'/'repairs'
FEE=4
def write(dest,name,rows):
    with (dest/(name+'.csv')).open('w',newline='') as stream:
        w=csv.DictWriter(stream,fieldnames=rows[0].keys(),lineterminator='\n')
        w.writeheader();w.writerows(rows)
def panel(name,d):
    o=len(d['used']);ref=d['ref']['values'];bug=d['bug']['values'];V=d['variants']
    assert ref==[0]*len(ref) and len(ref)==o+len(d['retained'])
    assert all(len(r['values'])==len(ref) and -2 not in r['values'][:o] for r in V)
    passing=[r['values'] for r in V if not any(r['values'][:o])]
    vclean=[v for v in passing if -1 not in v]
    uniq={tuple(v) for v in vclean if any(v)}
    return dict(program=name,official=d['official'],used=o,generated=d['generated'],extra=len(d['retained']),literal_mismatch=len(d['mismatches']),
        original_detected=int(any(bug[:o])),variants=len(V),official_match=len(passing),extra_failure=sum(any(v[o:]) for v in passing),
        extra_error=len(passing)-len(vclean),ordinary_difference=sum(any(v[o:]) for v in vclean),
        clean_distinct_misses=len(uniq),total_safe_return=sum(-1 not in r['values'] for r in V))
def select(d,variant='closest'):
    o=len(d['used']);base=tuple(d['ref']['values'])
    rows=[r for r in d['variants'] if r['broad_type']]
    if variant=='passing':
        rows=[r for r in rows if not any(r['values'][:o])]
    if variant=='half':
        rows=[r for r in rows if 2*r['values'][:o].count(0)>=o]
    def key(r):
        return (0 if variant=='hash' else -r['values'][:o].count(0),r['ast_hash'])
    # A uniform prior over distinct signatures, sorted into stable row order.
    unique={base}
    for r in sorted(rows,key=key):
        unique.add(tuple(r['values']))
        if len(unique)==10:break
    ret=sorted(unique)
    if variant=='flipped':
        ret=[tuple(reversed(v)) for v in ret]
    return ret
def classes(replies):
    d=defaultdict(int)
    for i,x in enumerate(replies):
        if x is not None:d[x]|=1<<i
    return tuple(sorted(d.values()))
def query_sets(X,official):
    """A reply class is a bit mask of worlds. Accepted proposals have no successor."""
    options={'none':(), 'examples':set(), 'full':set()}
    opts={k:[] for k in ('reject','first','mask','detail')}
    for j,col in enumerate(zip(*X)):
        z=classes(col)
        if len(z)>1:
            options['full'].add(z)
            if j<official:options['examples'].add(z)
    for i,x in enumerate(X):
        labels={m:[] for m in opts}
        for j,y in enumerate(X):
            diffs=tuple(k for k,(a,b) in enumerate(zip(x,y)) if a!=b)
            assert (not diffs)==(i==j)
            labels['reject'].append(0 if diffs else None)
            labels['first'].append(diffs[0] if diffs else None)
            labels['detail'].append((diffs[0],y[diffs[0]]) if diffs else None)
            labels['mask'].append(diffs or None)
        for k in opts:opts[k].append(classes(labels[k]))
    return {m:tuple(sorted(z)) for m,z in options.items()},opts

def decisions(n,menus):
    """Deduplicate identical nonterminal partitions and drop deterministic self-loops."""
    out=[() for _ in range(1<<n)]
    for s in range(1,1<<n):
        if s&(s-1):
            unique=set()
            for z in menus:
                parts=tuple(u&s for u in z if u&s)
                if parts!=(s,):unique.add(parts)
            out[s]=tuple(unique)
    return out
def exact(q,R,S,read):
    # Worst-case minimax and sum over worlds for an independently optimized
    # uniform-prior policy. In all cases a final successful submission is paid.
    lim=1<<q
    worst=[0]*lim;total=[0]*lim
    for s in range(1,lim):
        n=s.bit_count()
        if n==1:
            worst[s]=total[s]=FEE
            continue
        w=n*FEE; t=(n*(n+1)//2)*FEE
        for opt,price in ((S[s],FEE),(R[s],read)):
            for groups in opt:
                a=price;b=price*n
                for k in groups:
                    if worst[k]+price>a:a=worst[k]+price
                    b+=total[k]
                if a<w:w=a
                if b<t:t=b
        assert FEE<w<=n*FEE and FEE*n<t<=w*n
        worst[s]=w;total[s]=t
    return worst[-1],total[-1]
def value(name,d,selection,detail=False):
    X=select(d,selection);q=len(X);o=len(d['used'])
    options,feedback=query_sets(X,o)
    results=[]
    access=['none','examples','full'] if selection!='flipped' else ['none','full']
    R={a:decisions(q,options[a]) for a in access}
    ambiguity=max(sum(x[:o]==y[:o] for x in X) for y in X)
    for m,part in feedback.items():
        S=decisions(q,part)
        for a in access:
            for price in ([0] if a=='none' else [1,2,4,8] if detail else [2]):
                w,t=exact(q,R[a],S,price)
                if m=='reject' and a=='none':
                    assert (w,t)==(q*FEE,q*(q+1)//2*FEE)
                results.append(dict(program=name,selection=selection,worlds=q,feedback=m,access=a,read_quarters=price,
                         max_public_class=ambiguity if selection!='flipped' else '',worst_quarters=w,prior_total_quarters=t,
                         worst=w/FEE,uniform=t/(q*FEE)))
    z={(r['feedback'],r['access'],r['read_quarters']):r for r in results}
    for (m,a,price),r in z.items():
        for col in ('worst','uniform'):
            assert r[col]<=z[m,'none',0][col]
            if a=='full' and 'examples' in R:assert r[col]<=z[m,'examples',price][col]
            if price>=2 and detail:assert r[col]>=z[m,a,price//2][col]
            if m!='reject':assert r[col]<=z['reject',a,price][col]
            if m in ('detail','mask'):assert r[col]<=z['first',a,price][col]
    return results
def summarize(rows):
    grouped=defaultdict(list)
    for r in rows:
        key=(r['selection'],r['feedback'],r['access'],r['read_quarters'])
        grouped[key].append(r)
    out=[]
    for k,group in sorted(grouped.items()):
        s,m,a,c=k
        wc=[r['worst'] for r in group];mean=[r['uniform'] for r in group]
        out.append(dict(selection=s,feedback=m,access=a,read_quarters=c,programs=len(group),
                  mean_worst=statistics.mean(wc),median_worst=statistics.median(wc),
                  mean_uniform=statistics.mean(mean),median_uniform=statistics.median(mean)))
    return out
def interactions(rows):
    primary={r['program']:{} for r in rows}
    out=[]
    for r in rows:
        if r['selection']=='closest':primary[r['program']][r['feedback'],r['access'],r['read_quarters']]=r
    for n,z in primary.items():
        for b in ('first','mask','detail'):
            for metric in ('worst','uniform'):
                for p in (1,2,4,8):
                    x=z['reject','none',0][metric];y=z[b,'none',0][metric]
                    i=z['reject','full',p][metric];j=z[b,'full',p][metric]
                    out.append(dict(program=n,feedback=b,metric=metric,read_quarters=p,gain_no_access=x-y,
                        gain_full_access=i-j,marginal_difference=(x-y)-(i-j),
                        hybrid_extra=min(y,i)-j))
    return out
if __name__=='__main__':
    assert __debug__
    raw=json.loads((HERE/'matrix.json').read_text());assert len(raw)==31
    dest=Path(sys.argv[1]) if len(sys.argv)>1 else HERE
    dest.mkdir(parents=True,exist_ok=True)
    panels=[panel(n,d) for n,d in raw.items()]
    write(dest,'coverage',panels)
    print('Totals', {k:sum(r[k] for r in panels) for k in panels[0] if k!='program'},flush=True)
    rows=[]
    for n,d in raw.items():
        for s in ('closest','half','hash','flipped','passing'):
            rows+=value(n,d,s,s=='closest')
        print(n,len(select(d)),len(select(d,'half')),flush=True)
    (dest/'active.json').write_text(json.dumps({n:dict(official=len(d['used']),worlds=select(d)) for n,d in raw.items()},separators=(',',':'))+'\n')
    write(dest,'values',rows)
    write(dest,'summary',summarize(rows))
    write(dest,'interaction',interactions(rows))
