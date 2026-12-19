"""Deterministic finite-size checks, exact distributions and seeded graph sampling.
Python 3.10+, no external packages. No agent run times or repository data are simulated.
"""
import csv
import math
import random
from collections import Counter, deque
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "datasets" / "growth"
DATA.mkdir(exist_ok=True)
SIZES = (1, 2, 4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256)
TRIALS = 100_000
SEED = 20261218


def write(name, rows):
    with (DATA / name).open('w', newline='') as fh:
        out = csv.DictWriter(fh, fieldnames=rows[0].keys(), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def quantile(weights, pct):
    upto = 0
    den = sum(weights.values())
    for k in sorted(weights):
        upto += weights[k]
        if 100 * upto >= pct * den:
            return k
    raise ValueError(pct)


def stats(n, weights):
    mass = sum(weights.values())
    ksum = sum(k*w for k,w in weights.items())
    cost = sum(w << k for k,w in weights.items())
    med = quantile(weights,50)
    tail = share = 0
    # Smallest upper tail of whole K bins contributing at least half of E[2^K].
    for k in sorted(weights,reverse=True):
        tail += weights[k]
        share += weights[k] << k
        if 2*share >= cost:
            break
    return dict(N=n, mean_K=ksum/mass, median_K=med, p90_K=quantile(weights,90),
                p99_K=quantile(weights,99), median_tests=2**med, mean_tests=cost/mass,
                half_cost_min_K=k, tail_probability=tail/mass, tail_cost_share=share/cost)


def exact():
    weights = {1:1}
    rows, counts = [], []
    for n in range(1, max(SIZES)+1):
        mass = sum(weights.values())
        ksum = sum(k*w for k,w in weights.items())
        cost = sum(w << k for k,w in weights.items())
        assert mass == 2**(n-1) * math.factorial(n-1)
        assert n*mass**2 <= ksum**2 <= (2*n-1)*mass**2
        assert 2*4**(n-1)*mass <= 3**(n-1)*cost
        assert 3**(n-1)*(cost+mass) <= 3*4**(n-1)*mass
        assert (2*n-1)*weights[1] == ksum
        for j in range(1, n):
            assert (2*n-j-1)*weights[j+1] == 2*(n-j)*weights[j]
        if n in SIZES:
            print(stats(n,weights))
            counts.extend(dict(N=n,K=k,histories=w,total_histories=mass,
                               probability=w/mass, fraction_of_tests=(w<<k)/cost)
                          for k,w in sorted(weights.items()))
        rows.append(stats(n,weights))
        after = Counter()
        for k,w in weights.items():
            after[k] += (2*n-k)*w
            after[k+1] += k*w
        assert 3*sum(w << k for k,w in after.items()) == 8*n*cost + 2*ksum
        weights = after
    write('distribution.csv', counts)
    write('exact.csv', rows)
    return rows


def all_histories(live, maximum, counters):
    # Independent enumeration of every labeled tree and boundary assignment.
    n = len(live)
    counters[n][sum(live)] += 1
    if n == maximum:
        return
    for bit in (False,True):
        for parent in range(n):
            all_histories(live + (bit and live[parent],), maximum, counters)


def sample(rows):
    # Directly sample a random parent and edge for every new module.
    # Never use the one-dimensional Markov recurrence to draw K.
    rng = random.Random(SEED)
    out = {n:Counter() for n in SIZES}
    checkpoints = set(SIZES)
    for trial in range(TRIALS):
        live, k = [1], 1
        out[1][1] += 1
        for size in range(2,max(SIZES)+1):
            add = live[rng.randrange(size-1)] & rng.getrandbits(1)
            live.append(add)
            k += add
            if size in checkpoints:
                out[size][k] += 1
    estimates = []
    for n,w in out.items():
        row = stats(n,w)
        target = rows[n-1]
        row.update(trials=TRIALS,seed=SEED,max_K=max(w),
                   mean_tests_ratio_to_exact=row['mean_tests']/target['mean_tests'])
        estimates.append(row)
    write('simulation.csv',estimates)


def staged_ok(n,s):
    for i in range(n):
        state = (s >> (2*i)) & 3
        if state == 2:
            return False
        if state == 1:
            required = 0 if i == 0 else 3 << (2*i-2)
            if s & ((1 << (2*i))-1) != required:
                return False
    return True


def bfs(n,budget):
    start, goal = 0, 3 << (2*n-2)
    changes = [sum(1 << j for j in indices)
               for b in range(1,budget+1) for indices in combinations(range(2*n),b)]
    todo, seen = deque([(start,0)]), {start}
    while todo:
        state,steps = todo.popleft()
        if state == goal:
            return steps
        for mask in changes:
            new = state ^ mask
            if new not in seen and staged_ok(n,new):
                seen.add(new)
                todo.append((new,steps+1))
    raise AssertionError("unreachable")


def pairs(k):
    rows = [0, (1<<k)-1]
    for b in range((k-1).bit_length()):
        value = sum(((i>>b)&1)<<i for i in range(k))
        rows.extend((value,value ^ ((1<<k)-1)))
    for i,j in combinations(range(k),2):
        assert len({(x>>i & 1,x>>j & 1) for x in rows}) == 4
    return len(set(rows))


def self_test():
    hist = [Counter() for _ in range(8)]
    all_histories((True,),7,hist)
    for n in range(1,8):
        # Compare enumerated histogram to analytic atom recurrence.
        assert sum(hist[n].values()) == 2**(n-1)*math.factorial(n-1)
        for k in range(1,n):
            assert (2*n-k-1)*hist[n][k+1] == 2*(n-k)*hist[n][k]
    write('staging.csv',[dict(pairs=n,one_bit=bfs(n,1),two_bits=bfs(n,2))
                         for n in range(1,11)])
    with (DATA/'staging.csv').open() as fh:
        for row in csv.DictReader(fh):
            assert int(row['one_bit']) == 2**(int(row['pairs'])+1)-2
            assert int(row['two_bits']) == 1
    write('interaction.csv',[dict(flags=k,all_configurations=2**k,pair_suite=pairs(k))
                             for k in range(1,129)])
    # Figure 2, Table 5 of Ramasubbu et al. Equal weights for the four cell means.
    total_low = [41,19.83,15,29.33]
    total_high = [70.2,61.67,33.23,24.67]
    comp_low = [21.5,9.5,7.5,23.7]
    comp_high = [43.2,48.5,21.4,20.2]
    print('Comprehension share of difference:',(sum(comp_high)-sum(comp_low))/
          (sum(total_high)-sum(total_low)))



def double_exact():
    # For each history keep the root once, then all possible targets once each.
    rows = []
    for a in (1,2,3):
        root,targets = {1:1},{1:1}
        for n in range(1,257):
            m = sum(root.values())
            assert sum(targets.values()) == n*m
            if a == 3:
                cum = 0
                for t in range(1,n+1):
                    cum += root.get(t,0)
                    assert 8*n*cum <= 9*t*m
                assert 20*sum(w for k,w in targets.items() if k>=3) <= 9*n*m
            record = dict(N=n,p=a/4)
            for name,counts in [('root',root),('uniform',targets)]:
                mass = sum(counts.values())
                record.update({name+'_median_K':quantile(counts,50),
                               name+'_mean_K':sum(k*w for k,w in counts.items())/mass,
                               name+'_mean_tests':sum(w<<k for k,w in counts.items())/mass,
                               name+'_p_le_2':(counts.get(1,0)+counts.get(2,0))/mass})
            rows.append(record)
            def grow(weights):
                out = Counter()
                for k,w in weights.items():
                    miss = (4*n-a*k)**2
                    out[k] += miss*w
                    out[k+1] += ((4*n)**2-miss)*w
                return out
            root,targets = grow(root),grow(targets)
            targets[1] += sum(root.values())
    write('two_parents.csv', rows)


def double_sample():
    # All 256 possible feature targets are encoded in one int per node.
    # Bit i in masks[j] marks relevance of j to target i. Edges are iid.
    rng = random.Random(SEED+1)
    rows = []
    n,trials = 256,10000
    for a in (1,2,3):
        roots,uniform = Counter(),Counter()
        for _ in range(trials):
            masks = [1]
            for i in range(1,n):
                mask = 1<<i
                for edge in range(2):
                    parent = rng.randrange(i)
                    if rng.getrandbits(2)<a:
                        mask |= masks[parent]
                masks.append(mask)
            bit = 1<<rng.randrange(n)
            roots[sum(v&1 for v in masks)] += 1
            uniform[sum(bool(v&bit) for v in masks)] += 1
        for name,c in [('root',roots),('uniform',uniform)]:
            rows.append(dict(N=n,p=a/4,trials=trials,seed=SEED+1,target=name,
                        median_K=quantile(c,50),mean_K=sum(k*w for k,w in c.items())/trials,
                        p_le_2=(c[1]+c[2])/trials))
    write('two_parents_simulation.csv',rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    self_test()
    double_exact()
    double_sample()
    sample(exact())
    print("All checks passed")
