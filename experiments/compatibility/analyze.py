#!/usr/bin/env python3
"""Analyze finite compatibility probes. Standard library unless --milp is requested."""
import argparse
from collections import Counter
import csv
from fractions import Fraction
from functools import cache
import json
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parents[2] / "datasets" / "compatibility"


def read(path):
    with path.open(newline="", encoding="utf8") as f:
        return list(csv.DictReader(f))


def write(path, rows):
    with path.open("w", newline="", encoding="utf8") as f:
        w = csv.DictWriter(f, list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def bit_ids(s):
    while s:
        probe = s & -s
        yield probe.bit_length() - 1
        s -= probe


def bits(ids):
    return sum(1 << i for i in sorted(set(ids)))


def mask(row, n):
    return bits(j for j in range(n) if int(row[str(j)]) != 0)


def simplify(rows):
    # If T ⊆ U, then every suite meeting T already meets U.
    ans = []
    for r in sorted(set(rows), key=lambda r: (r.bit_count(), r)):
        if all(r & s != s for s in ans):
            ans.append(r)
    return tuple(ans)


def branches(rows):
    # Partition by the first selected probe in the smallest remaining support.
    # Every irredundant cover follows a unique path.
    excluded = 0
    for i in bit_ids(rows[0]):
        p = 1 << i
        yield p, simplify(r & ~excluded for r in rows if r & p == 0)
        excluded |= p


@cache
def cover_stats(rows):
    """Return minimum size, number of minimum suites, one witness and their intersection."""
    if not rows:
        return 0, 1, 0, 0
    if rows[0] == 0:
        return float("inf"), 0, 0, 0
    k, count, first, common = float("inf"), 0, 0, 0
    for p, sub in branches(rows):
        size, mult, witness, must = cover_stats(sub)
        if not mult:
            continue
        if size+1 < k:
            k, count, first, common = size+1, mult, p | witness, p | must
        elif size+1 == k:
            count += mult
            common &= p | must
    return k, count, first, common


def tie_histogram(rows, tests):
    """Exact frequency table of held-out totals across all train-optimal suites."""
    @cache
    def rec(rs, left):
        if not rs:
            return {0: 1}
        k = cover_stats(rs)[0]
        hist = Counter()
        for p, sub in branches(rs):
            if cover_stats(sub)[0] + 1 != k:
                continue
            new = tuple(r for r in left if not p & r)
            for score, count in rec(sub, new).items():
                hist[score+len(left)-len(new)] += count
        return hist
    return rec(rows, tuple(sorted(tests)))


def packing_count(rows, groups):
    """Independent exact count when packing size equals known optimum.

    Every such optimum chooses one probe from each disjoint support. Reject
    any selection unless its union meets every other training constraint.
    """
    @cache
    def rec(rest, left):
        if not rest:
            return int(not left)
        return sum(rec(rest[1:], tuple(r for r in left if not r & (1 << j)))
                   for j in bit_ids(rest[0]))
    return rec(tuple(groups), rows)


def hit_count(suite, tests):
    return sum(bool(suite & r) for r in tests)


def greedy(training, n):
    """Largest number of newly detected mutant IDs. Break ties by probe ID."""
    out = []
    while training:
        j = max(range(n), key=lambda j: hit_count(1 << j, training))
        out.append(j)
        training = [r for r in training if not r & (1 << j)]
    return out


def uniform_hits(tests, n, k):
    """Expected detected count for k cases sampled uniformly without replacement."""
    all_suites = comb(n, k)
    return sum((1-Fraction(comb(n-r.bit_count(), k), all_suites) for r in tests), Fraction())


def score(train, tests, n, order):
    rows = simplify(train)
    k, count, first, common = cover_stats(rows)
    hist = tie_histogram(rows, tests)
    assert sum(hist.values()) == count
    assert hit_count(first, train) == len(train)
    picks = greedy(train, n)
    return dict(train=len(train), held=len(tests), k=k, optima=count,
                mandatory=common.bit_count(), greedy_k=len(picks),
                min_hits=min(hist), max_hits=max(hist),
                mean_hits=float(Fraction(sum(i*c for i,c in hist.items()), count)),
                first_hits=hit_count(first, tests),
                greedy_hits=hit_count(bits(picks[:k]), tests),
                balanced_hits=hit_count(bits(order[:k]), tests),
                uniform_hits=float(uniform_hits(tests,n,k)))


def verify(rows, cert):
    suite = cert["cover"]
    ids = cert["packing"]
    assert len(suite) == len(set(suite)) == len(ids) == len(set(ids))
    assert all(0 <= r < len(rows) for r in ids)
    assert all(r & bits(suite) for r in rows)
    used = 0
    for i in ids:
        assert rows[i] > 0 and rows[i] & used == 0
        used |= rows[i]
    return len(suite)


def ip(rows, n):
    """Synthesize a primal hitting set and a disjoint-row packing in HiGHS."""
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    A = np.array([[int(bool(r & (1 << i))) for i in range(n)] for r in rows])
    def solve(c, matrix, lo, hi):
        s = milp(c, bounds=Bounds(0, 1), integrality=1,
                 constraints=LinearConstraint(matrix, lo, hi),
                 options={"mip_rel_gap":0.0})
        assert s.success, s.message
        return np.flatnonzero(s.x > .5).tolist()
    return {"cover":solve(np.ones(n), A, 1, np.inf),
            "packing":solve(-np.ones(len(rows)), A.T, 0, 1)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=HERE)
    parser.add_argument("--milp", action="store_true", help="also solve both finite certificates with SciPy")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Rerun without -O so certificate checks execute.")
    d = args.data
    probes = read(d/"probes.csv")
    matrix = read(d/"matrix.csv")
    mutants = read(d/"mutants.csv")
    n = len(probes)
    assert len(matrix) == len(mutants)
    # Balanced, model-free baseline. Cycle the (operator, expected bit)
    # cells ordered by operator then expected bit, using corpus order within each.
    order = []
    strata = {}
    for i, row in enumerate(probes):
        assert i == int(row["probe"])
        strata.setdefault((row["operator"],row["expected"]), []).append(i)
    for j in range(max(map(len, strata.values()))):
        order += [strata[s][j] for s in sorted(strata) if j < len(strata[s])]
    assert sorted(order) == list(range(n))
    meta, rows, expanded = [], [], []
    for i,(m,x) in enumerate(zip(mutants, matrix)):
        assert int(m["id"]) == int(x["id"]) == i
        vals = [int(x[str(j)]) for j in range(n)]
        assert (vals.count(1), vals.count(2)) == (int(m["differences"]),int(m["nonboolean"]))
        assert all(z in (0,1,2) for z in vals)
        if max(vals):
            expanded.append(mask(x,n))
        if max(vals) == 1:
            rows.append(mask(x,n))
            meta.append(m)
    cert = json.loads((HERE/"certificate.json").read_text())
    summary = dict(probes=n, mutants=len(matrix), unchanged=len(matrix)-len(expanded),
                   exceptional=len(expanded)-len(rows))
    for name, sample in [("primary", rows),("including_exceptions", expanded)]:
        k, total, example, shared = cover_stats(simplify(sample))
        assert hit_count(example, sample) == len(sample)
        if args.milp:
            pair = ip(sample,n)
            assert verify(sample, pair) == k
            print("MILP", name, pair)
        if name == "primary":
            assert max(cert["cover"]) < n and min(cert["cover"]) >= 0
            assert verify(rows,cert) == k
        hints = greedy(sample,n)
        summary[name] = dict(detectable=len(sample), patterns=len(set(sample)),
                             minimal_patterns=len(simplify(sample)), minimum=k,
                             optimal_suites=total, mandatory=list(bit_ids(shared)),
                             greedy=hints, balanced_hits=hit_count(bits(order[:k]),sample),
                             uniform_hits=float(uniform_hits(sample,n,k)))
    # Conditional inclusion frequencies across the entire set of optima.
    support = simplify(rows)
    k, count, _, common = cover_stats(support)
    alts = []
    for i in range(n):
        freq = tie_histogram(support,[1<<i]).get(1,0)
        # Independent test for membership: forcing i permits optimum size
        # precisely when the rows not meeting i have optimum k−1.
        residual = simplify(r for r in support if not (1<<i) & r)
        forced_k, forced_n, _, _ = cover_stats(residual)
        assert freq == (forced_n if forced_k == k-1 else 0)
        alts.append(dict(probe=i,mutants_detected=hit_count(1<<i,rows),
                         containing_optima=freq))
    assert sum(x["containing_optima"] for x in alts) == k*count
    assert [x["probe"] for x in alts if x["containing_optima"]==count] == list(bit_ids(common))
    assert count == packing_count(support, [rows[j] for j in cert["packing"]])
    write(d/"probe_stats.csv",alts)
    summary["primary"]["never_selected"] = sum(x["containing_optima"]==0 for x in alts)
    releases = {r["version"]:mask(r,n) for r in read(d/"published.csv")}
    diffs = {v:r for v,r in releases.items() if r}
    aug = json.loads((HERE/"augmented_certificate.json").read_text())
    extra = aug["additional_packing_release"]
    augmented = rows + list(diffs.values())
    lb = aug["packing"]+[len(rows) + list(diffs).index(extra)]
    assert verify(augmented,dict(cover=aug["cover"],packing=lb)) == k+1
    assert all(0 <= j < n for j in aug["cover"])
    k2, count2, _, forced = cover_stats(simplify(augmented))
    assert k2 == k+1 and count2 == count
    assert releases["23.2"] == 1<<75 and releases["22.0"] == bits([75,76])
    assert all(x["containing_optima"] == 0 for x in (alts[75],alts[76]))
    assert all(r & (1 << 75) for r in diffs.values())
    summary["augmented"] = dict(differing_versions=list(diffs), minimum=k2,
                                optimal_suites=count2, mandatory=list(bit_ids(forced)))
    print(json.dumps(summary))
    (d/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    folds = []
    for by in ("family", "module"):
        for key in sorted({m[by] for m in meta}):
            train = [r for m,r in zip(meta,rows) if m[by] != key]
            held = [r for m,r in zip(meta,rows) if m[by] == key]
            novel = sorted(set(held)-set(train))
            for kind,tests in (("mutants",held),("novel_patterns",novel)):
                s = score(train,tests,n,order)
                folds.append(dict(split=by, group=key, unit=kind, **s))
    write(d/"folds.csv", folds)
    results = []
    for release in read(d/"published.csv"):
        r = mask(release,n)
        s = score(rows,[r],n,order)
        results.append(dict(release=release["version"], differences=r.bit_count(),
                            exceptional=sum(int(release[str(j)])==2 for j in range(n)),
                            pattern_in_training=int(r in rows),
                            supplied_suite_hits=int(bool(r & bits(cert["cover"]))), **s))
    write(d/"release_transfer.csv",results)
    for group in ("family","module"):
        for kind in ("mutants","novel_patterns"):
            sub = [f for f in folds if f["split"]==group and f["unit"]==kind]
            print(group,kind,{k:sum(f[k] for f in sub) for k in
                 ("held","min_hits","max_hits","mean_hits","first_hits","greedy_hits","balanced_hits","uniform_hits")})


if __name__ == "__main__":
    main()
