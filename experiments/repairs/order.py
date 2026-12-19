"""How much does reporting order matter in QuixBugs behavior reconstruction?
All checks run. Each full proposal costs one. No direct reads are available.
Every comparison uses identical active rows. Frequencies count every ordered
pair in the panel unless the ordering is conditioned on a proposed row.
"""
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache
import csv,json,sys,statistics,random
from analyze import write
D=Path(__file__).resolve().parents[2]/'datasets'/'repairs'
def counts(rows,n):
    if not rows:return [0]*n
    # Number of unequal ordered pairs. Equal pairs contribute zero.
    return [len(rows)**2-sum(m*m for m in Counter(col).values()) for col in zip(*rows)]
def conditional(x,rows):
    return [sum(x[j]!=y[j] for y in rows) for j in range(len(x))]
def evaluate(X):
    # The reporting order may depend on the known proposed row. It is held
    # fixed across all possible targets for that proposal.
    q=len(X);n=len(X[0])
    diffs=[[tuple(k for k in range(n) if x[k]!=y[k]) for y in X] for x in X]
    @lru_cache(None)
    def value(menu):
        vals=[0]*(1<<q)
        for s in range(1,len(vals)):
            best=s.bit_count()
            if best>1:
                for outcomes in menu:
                    worst=0
                    for subset in outcomes:
                        t=subset&s
                        if t==s:
                            worst=best
                            break
                        worst=max(worst,vals[t])
                        if worst+1>=best:break
                    best=min(best,1+worst)
                    if best==2:break
            vals[s]=best
        return vals[-1]
    def run(scores=None,common=False,all_errors=False):
        menu=[]
        for i,d in enumerate(diffs):
            parts=defaultdict(int)
            for j,z in enumerate(d):
                if i==j:
                    assert not z
                    continue
                assert z
                if all_errors:r=z
                elif scores is None:r=z[0]
                else:
                    order=scores[i]
                    # z is increasing so ties always break by original index
                    r=(max if common else min)(z,key=order.__getitem__)
                parts[r]|=1<<j
            menu.append(tuple(sorted(parts.values())))
        return value(tuple(menu))
    return run

def one(name,g,d):
    X=list(map(tuple,g['worlds']));n=len(X[0]);q=len(X)
    all_safe={tuple(v['values']) for v in d['variants'] if min(v['values'])>=0}
    eligible={tuple(v['values']) for v in d['variants'] if v['broad_type']}
    hold=sorted(eligible-set(X))
    relaxed=sorted(all_safe-set(X))
    assert set(hold)<=set(relaxed) and not set(X).intersection(relaxed)
    run=evaluate(X)
    r=dict(program=name,worlds=q,inputs=n,calibration=len(hold),relaxed_calibration=len(relaxed),
           standard=run(),full=run(all_errors=True))
    for stem,rows in [('target',X),('cross',hold),('relaxed',relaxed)]:
        global_scores=[counts(rows,n)]*q
        per=[conditional(x,rows) for x in X]
        for kind,scores in [('global',global_scores),('proposal',per)]:
            for label,common in [('rare',False),('common',True)]:
                # With fewer than two calibration rows, fall back to original
                # order for both methods so paired support stays identical.
                z=run(scores,common) if len(rows)>=2 else r['standard']
                assert r['full']<=z<=q
                r[stem+'_'+kind+'_'+label]=z
            if stem=='cross':
                # A zero count can mean weak coverage in the calibration set.
                # Repeat with all unseen disagreement columns placed last.
                positive=[[v or (1+len(hold)**2) for v in row] for row in scores]
                penalty=run(positive) if len(hold)>=2 else r['standard']
                assert r['full']<=penalty<=q
                r[stem+'_'+kind+'_zero_last']=penalty
    # A single permutation is fixed across every possible proposal/world.
    # The planner knows that permutation when solving the game. Average the
    # optima across 128 independent random label permutations per program.
    rng=random.Random('quix/order/v1/'+name)
    random_actions=[run([rng.sample(range(n),n)]*q) for _ in range(128)]
    assert r['full']<=min(random_actions)<=max(random_actions)<=q
    r['random_order_128']=statistics.mean(random_actions)
    return r
def main():
    assert __debug__
    dest=D if len(sys.argv)==1 else Path(sys.argv[1])
    games=json.loads((D/'active.json').read_text())
    data=json.loads((D/'matrix.json').read_text())
    expected={(r['program'],r['feedback']):int(float(r['worst'])) for r in csv.DictReader(open(D/'values.csv'))
             if r['selection']=='closest' and r['access']=='none'}
    rows=[one(n,g,data[n]) for n,g in games.items()]
    assert len(rows)==31
    for r in rows:
        assert r['standard']==expected[r['program'],'first']
        assert r['full']==expected[r['program'],'mask']
    write(dest,'order',rows)
    result=[]
    for panel,z in [('all',rows),('calibrated',[r for r in rows if r['calibration']>=2]),
                    ('relaxed_calibrated',[r for r in rows if r['relaxed_calibration']>=2])]:
        for order in list(rows[0])[5:]:
            avg=lambda name:statistics.mean(r[name] for r in z)
            gap=sum(r['standard']-r['full'] for r in z)
            change=sum(r['standard']-r[order] for r in z)
            result.append(dict(panel=panel,ordering=order,programs=len(z),mean_cost=avg(order),
                     better=sum(r[order]<r['standard'] for r in z),tie=sum(r[order]==r['standard'] for r in z),
                     worse=sum(r[order]>r['standard'] for r in z),matches_full=sum(r[order]==r['full'] for r in z),
                     net_saved=change,baseline_gap=gap,fraction_closed=change/gap if gap else ''))
    write(dest,'order_summary',result)
    for r in result:
        if r['panel']=='all':print(r['ordering'],round(r['mean_cost'],3),r['better'],r['tie'],r['worse'],r['matches_full'],round(r['fraction_closed'],3))
if __name__=='__main__':main()
