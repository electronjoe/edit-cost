"""Can a change to which failure gets displayed improve a fixed test panel?
The price is flat per submitted patch. The entire panel always runs.
The planner is given a calibrated table of responses, not a future answer.
A label permutation does not depend on the target. Fewer than five nonempty
distinct disagreement classes occur on each retained task.
"""
import json,csv
from pathlib import Path
from itertools import permutations
from fractions import Fraction as F
from statistics import mean
from solve import game
D=Path(__file__).resolve().parents[2]/'datasets'/'landscapes'
def eval_cost(item,order):
    f=[[i for i in order if i in v] if -1 not in v else [-1] for v in item['failures']]
    assert all(bool(v)==bool(w) for v,w in zip(item['failures'],f))
    cost,_=game(dict(item,failures=f),'first','none',0,False)
    return cost//2
def row(item):
    # Group tests with identical failures on every actual variant. A random
    # permutation of all labelled test cases induces a size-biased draw without replacement.
    groups={}
    for j in range(item['inputs']):
        subset=tuple(i for i,v in enumerate(item['failures']) if j in v)
        if subset:groups.setdefault(subset,[]).append(j)
    assert 1<=len(groups)<=4
    rep=[js[0] for js in groups.values()]
    shape={js[0]:len(k) for k,js in groups.items()}
    count={js[0]:len(js) for k,js in groups.items()}
    vals=[];total=F(0)
    for order in permutations(rep):
        prob=F(1);left=sum(count.values())
        for i in order:
            prob*=F(count[i],left);left-=count[i]
        z=eval_cost(item,order);vals.append((z,order,prob));total+=prob
    assert total==1
    rare=eval_cost(item,sorted(rep,key=lambda j:shape[j]))
    common=eval_cost(item,sorted(rep,key=lambda j:-shape[j]))
    baseline=eval_cost(item,rep)
    assert 2*baseline==game(item,'first','none',0,False)[0]
    opaque=game(item,'opaque','none',0,False)[0]//2
    allbad=game(item,'all','none',0,False)[0]//2
    assert opaque>=max(vals)[0]>=min(vals)[0]>=allbad
    # If an unsupported task has non-deterministic failures, none of these
    # conclusions carry over automatically to retests on other inputs.
    return [item['task'],len(groups),len(vals),opaque,baseline,rare,common,float(sum(z*p for z,_,p in vals)),min(vals)[0],max(vals)[0],allbad,' '.join(map(str,min(vals)[1]))]
rows=[row(i) for i in json.loads((D/'observations.json').read_text()) if i['primary']]
with (D/'order.csv').open('w') as f:
    w=csv.writer(f);w.writerow('task classes permutations opaque standard rare_first common_first random_mean best worst full best_order'.split());w.writerows(rows)
for r in rows:print(*r)
print('means',*[mean(r[j] for r in rows) for j in range(3,11)])
