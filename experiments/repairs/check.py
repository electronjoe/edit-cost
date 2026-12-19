"""Independent check of all costs in the primary games from active.json.
Uses explicit support tuples and memoized recursion. No bitset or DP imports.
"""
import csv,json
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
D=Path(__file__).resolve().parents[2]/'datasets'/'repairs'

def observations(worlds,fb):
    responses=[]
    for i,w in enumerate(worlds):
        replies={}
        for j,a in enumerate(worlds):
            fail=[idx for idx in range(len(w)) if w[idx]!=a[idx]]
            if not fail:
                assert i==j
                continue
            if fb=='reject':x=True
            elif fb=='first':x=min(fail)
            elif fb=='detail':x=(min(fail),a[min(fail)])
            elif fb=='mask':x=frozenset(fail)
            else:raise ValueError(fb)
            replies[j]=x
        responses.append(replies)
    return responses

def checker(worlds,tests,feedback):
    queries=list({tuple(row[j] for row in worlds) for j in range(tests)})
    actions=[(False,obs) for obs in observations(worlds,feedback)]+[(True,dict(enumerate(col))) for col in queries]
    prices=(1,2,4,8) if tests else (0,)
    @lru_cache(None)
    def solve(S):
        # Jointly compute independent optimum for each cost using one traversal.
        w=[10**6]*len(prices);a=[10**6]*len(prices)
        for read,obs in actions:
            groups=defaultdict(list)
            for u in S:
                if u in obs:groups[obs[u]].append(u)
            if max(map(len,groups.values()),default=0)==len(S):continue
            descendants=[solve(tuple(g)) for g in groups.values()]
            for k,p in enumerate(prices):
                charge=p if read else 4
                wc=charge+max((entry[0][k] for entry in descendants),default=0)
                total=len(S)*charge+sum(entry[1][k] for entry in descendants)
                if wc<w[k]:w[k]=wc
                if total<a[k]:a[k]=total
        return w,a
    worst,total=solve(tuple(range(len(worlds))))
    solve.cache_clear()
    return dict(zip(prices,zip(worst,total)))

def palindrome(rows):
    # Compare the response partitions in the measured game with the four
    # informative classes and the constant class encoded by Palindrome.cell.
    import hashlib
    lean=D.parents[1]/'EditCost/Feedback/Palindrome.lean'
    assert hashlib.sha256(lean.read_bytes()).hexdigest()=='5dc82e7c72a4b0602ec97b1cb0cde5b8aff5f0ddcae8e5fccb209cbfe40c405d'
    assert len(rows)==10 and {len(r) for r in rows}=={69}
    groups={10:set(),11:{8,9},12:{6,7},13:{5},14:{1,2,3,4,8,9}}
    def key(col):
        # Compare equivalence relations, independent of the value labels.
        return tuple(tuple(u==v for v in col) for u in col)
    types={k:key([w if w in S else 0 for w in range(10)]) for k,S in groups.items()}
    cols=list(zip(*rows))
    assert set(map(key,cols))==set(types.values())
    pos={0:11,4:12,5:13,65:14}
    for k,i in pos.items():assert key(cols[k])==types[i]
    for i,x in enumerate(rows):
        for j,y in enumerate(rows):
            a=next((k for k,(u,v) in enumerate(zip(x,y)) if u!=v),None)
            encoded=0 if a is None else pos[a]
            b=next((k for k in range(11,15) if not types[k][i][j]),0)
            assert encoded==b and (b==0)==(i==j)
    print('All 69 access partitions and 100 proposal/target replies match the Palindrome model up to relabeling.')

def main():
    assert __debug__
    games=json.loads((D/'active.json').read_text())
    palindrome(games["next_palindrome"]["worlds"])
    source=json.loads((D/'matrix.json').read_text())
    recs=list(csv.DictReader(open(D/'values.csv')))
    target={(r['program'],r['access'],r['feedback'],int(r['read_quarters'])):
           (int(r['worst_quarters']),int(r['prior_total_quarters'])) for r in recs if r['selection']=='closest'}
    assert len(target)==31*36 and len(games)==31
    for n,g in games.items():
        d=source[n];rows=g['worlds'];tests=g['official'];extra=len(d['retained'])
        assert len(d['used'])==tests
        expected=[d['ref']['values']]
        variants=sorted([r for r in d['variants'] if r['broad_type']],key=lambda v:(sum(x!=0 for x in v['values'][:tests]),v['ast_hash']))
        for z in variants:
            row=z['values']
            assert len(row)==tests+extra and min(row)>=0
            if row not in expected:expected.append(row)
        assert sorted(expected[:10])==rows
        for fb in ('reject','first','mask','detail'):
            for access,count in [('none',0),('examples',tests),('full',tests+extra)]:
                check=checker(rows,count,fb)
                for price,pair in check.items():
                    orig=target.pop((n,access,fb,price))
                    assert pair==orig,(n,access,fb,price,pair,orig)
    assert not target
    print('Matched both independently optimized costs in all 1,116 primary games.')
if __name__=='__main__':main()
