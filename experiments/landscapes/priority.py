"""Find an order preserving failure reports, or return a collision certificate.
Example: python3 priority.py --task encode__starlette-2815
Custom input: JSON array of lists of failed case IDs. Use strings or integers,
all of the same type. Empty lists are accepted. No raw test text is needed.
"""
import argparse,collections,json,csv,itertools
from pathlib import Path
D=Path(__file__).resolve().parents[2]/'datasets'/'landscapes'

def priority(reports):
    counts=collections.Counter(tuple(sorted(set(r))) for r in reports if r)
    rows=set(counts)
    if len(rows)>900:raise ValueError('This demonstration uses recursive matching. Use at most 900 distinct failure reports.')
    rest=rows.copy();order=[];decode=[]
    while rest:
        hits=collections.Counter(j for row in rest for j in row)
        keys=[j for j,v in hits.items() if v==1]
        if not keys:break
        j=min(keys)
        target,=[r for r in rest if j in r]
        order.append(j);decode.append([j,list(target)])
        rest.remove(target)
    # A counterexample family in which every present label occurs at least twice.
    if rest:assert min(collections.Counter(j for row in rest for j in row).values())>=2
    labels=sorted(set().union(*rows))
    order.extend(sorted(set(labels)-set(order)))
    def firstnames(order):return [min(row,key=order.index) for row in sorted(rows)]
    assert (len(set(firstnames(order)))==len(rows))==(not rest)
    if not rest:
        assert all(tuple(dict(decode)[k])==r for r,k in zip(sorted(rows),firstnames(order)))
    # Optional fallback when the entire report is available internally.
    # Choose a different genuinely failing case ID for each distinct set.
    owners={}
    def insert(row,used):
        for j in row:
            if j in used:continue
            used.add(j)
            if j not in owners or insert(owners[j],used):
                owners[j]=row;return True
        return False
    for row in sorted(rows):insert(row,set())
    m=sorted(owners.items())
    assert len(set(owners.values()))==len(owners) and all(j in row for j,row in m)
    # Alternating paths give an explicit Hall obstruction when no injection exists.
    blocked=rows-set(owners.values())
    while blocked:
        before=len(blocked)
        for row in list(blocked):
            for j in row:
                assert j in owners
                blocked.add(owners[j])
        if len(blocked)==before:break
    if blocked:assert len(set().union(*blocked))<len(blocked)
    freq={j:sum(v for r,v in counts.items() if j in r) for j in labels}
    rare=sorted(labels,key=lambda j:freq[j])
    return dict(maximum_matching=m,distinct_reports=len(rows),lossless_priority=not rest,
                priority=order if not rest else None,decoder=decode if not rest else None,
                obstruction=sorted(rest),fallback_rare_first=rare,
                rare_lossless=len(set(firstnames(rare)))==len(rows),
                injective_selector=len(owners)==len(rows),
                selector=m if len(owners)==len(rows) else None,hall_obstruction=sorted(blocked))
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    opts=parser.add_mutually_exclusive_group()
    opts.add_argument('--task');opts.add_argument('--input',type=Path)
    a=parser.parse_args()
    if a.input:
        print(json.dumps(priority(json.loads(a.input.read_text())),indent=2));return
    obs=json.loads((D/'observations.json').read_text())
    # A collection/import failure gets its own label and is not a test case.
    trial={x['task']:priority([v for v in x['failures'] if v and v[0]>=0]) for x in obs if x['primary']}
    if a.task:
        print(json.dumps(trial[a.task],indent=2));return
    (D/'priority.json').write_text(json.dumps(trial,sort_keys=True,indent=1)+'\n')
    for k in ('lossless_priority','rare_lossless','injective_selector'):
        print(k,sum(z[k] for z in trial.values()),len(trial))
    for name,z in trial.items():
        print(name,z['distinct_reports'],len(z['obstruction']),len(z['hall_obstruction']))
    # Exhaust independent small truth tables using up to three labels.
    subsets=[s for n in [1,2,3] for s in itertools.combinations(range(3),n)]
    for i in range(1<<7):
        f=[s for j,s in enumerate(subsets) if i>>j&1];d=priority(f)
        assert d['lossless_priority']==any(len({min(v,key=p.index) for v in f})==len(f) for p in itertools.permutations(range(3)))
        assert d['injective_selector']==any(len(set(v))==len(v) for v in itertools.product(*f))
if __name__=='__main__':main()
