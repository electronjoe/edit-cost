# One-bit compatibility decisions on Python packaging

The decision is whether to enable a candidate implementation of a version-membership operation. Enable exactly when the candidate agrees with the pinned reference on all 163 specified inputs. Probing one input costs one unit. The tester knows the corpus and candidate family but can observe the unknown candidate only through membership results. In this finite problem, an all-pass path must distinguish the baseline from every incompatible candidate.

## Main result

The smallest suite distinguishing all 80 Boolean-changing single edits uses **17 probes**. There are **16,281,216** such suites. Five probes appear in every optimum. Eighty probes appear in none. The number of possible suites disguises a common gap.

All those minimum suites detect the differences of published versions 20.9 and 21.3 from the pinned 25.0 reference. **Every one misses the differences of 22.0 and 23.2.** A single extra test, probe 75, fixes this retrospective gap and is necessary if 23.2 is included. That raises the exact minimum to 18. This particular case exercises an epoch, wildcard, and extra trailing zero in the specifier. The packaging [24.0 release notes, item 683](https://packaging.pypa.io/en/stable/changelog.html) document a correction for matching a specifier with an epoch and more components than its prospective version. Search the changelog for “683”.

| Published candidate | Disagreements among 163 | Detection by any minimum 17-probe suite |
|---|---:|---|
| 20.9 | 8 | Always |
| 21.3 | 7 | Always |
| 22.0 | 2, probes 75 and 76 | Never |
| 23.2 | 1, probe 75 | Never |
| 24.2, 26.0, 26.1, 26.2, 26.3 and 26.4 | 0 each | No discrepancy to detect |

The old releases serve as a historical replay. Their outcomes were excluded from fitting the 17-probe suites. The 25.0 tests postdate the historical changes. Using the observed release differences to pick probe 75 is an explicitly retrospective repair. Agreement on this corpus establishes no equivalence on other inputs or APIs. Disagreement with a later version need not mean an earlier release violated its intended contract.

## Reproduction

The data and witnesses are in [datasets/compatibility](../../datasets/compatibility). From this directory, use CPython 3.12 without optimization. The first two commands use only the Python standard library. The first recomputes all statistics from the included observations and rewrites the derived CSV and JSON reports. The second checks that the separate generated Lean instance matches its inputs. The third optionally solves the integer programs again with SciPy. The original run used CPython 3.12.16, NumPy 2.3.5 and SciPy 1.17.0.

```sh
python3 analyze.py
python3 generate_lean.py --check
python3 analyze.py --milp
```

To rerun the actual code experiment in a new directory, use a clean environment and these commands. No upstream source code is redistributed here. This step downloads and executes hash-pinned upstream package modules in memory. No release is installed. The optional cache belongs outside the project. The final loop checks that all generated observations and reports match the archived files byte for byte.

```sh
work=$(mktemp -d)
python3 generate.py --cache "$work/downloads" --output "$work/replay"
python3 analyze.py --data "$work/replay"
for f in "$work/replay"/*; do cmp "$f" "../../datasets/compatibility/$(basename "$f")"; done
python3 generate.py --cache "$work/downloads" --show 75 76
```

Each release URL and SHA-256 checksum was obtained from [PyPI release metadata](https://pypi.org/pypi/packaging/json) and frozen in `releases.json`. The pinned reference is [packaging 25.0](https://pypi.org/project/packaging/25.0/). Its 163 probes come from the two lists in [TestSpecifier.test_specifiers](https://github.com/pypa/packaging/blob/25.0/tests/test_specifiers.py). There are 84 true and 79 false cases. The generator parses their literal parameters, keeps first occurrence order and checks all expected answers against an unmutated run before collecting any mutant outcomes. The invocation is `Specifier(spec, prereleases=True).contains(version)` with a version string. Other call forms, unrelated tests and other APIs are outside the corpus.

## What changed

Each candidate changes one syntax-tree site inside a function body of `specifiers.py` or `version.py` in version 25.0. All eligible sites are used, including sites the corpus may never execute. The families are as follows.

| Name | Transformation |
|---|---|
| boolean | Flip a Boolean literal |
| branch | Negate the test of a statement or expression conditional |
| connective | Exchange logical conjunction and disjunction |
| increment | Increment an integer literal by one, including indices |
| reverse | Replace a single comparison operator by its logical opposite |
| strict | Toggle the strictness of an order comparison |
| tuple | Omit one element from a directly returned tuple |

Of 241 edits, 124 gave the same answers throughout the corpus. Such edits are indistinguishable on these probes. Another 37 produced an exception or non-Boolean value at least once. The primary analysis uses the remaining 80 candidates, which give a Boolean on every probe and disagree at least once. Including the 37 exceptional candidates and treating every non-Boolean as a discrepancy still gives an optimum of 17. The 80 primary rows have 55 distinct sets of discrepancies, including 22 inclusion-minimal sets. Greedy selection by number of newly detected mutant IDs, ties by increasing probe ID, uses 18 probes to cover all 80.

## Certificates and exact counting

- `probes.csv` records zero-based probe IDs, operator and expected truth bit. `mutants.csv` records original row IDs and AST site metadata. Source lines start at one. Columns and edit indices start at zero.
- `matrix.csv` and `published.csv` contain only numeric outcomes after an ID or version column. Zero means agreement, one a Boolean discrepancy, and two a non-Boolean result or exception. Primary rows have maximum entry exactly one among their 163 probe columns.
- `certificate.json` supplies 17 probes meeting every primary row and 17 primary rows with pairwise disjoint probe supports. Packing IDs index the filtered 80 rows in original order. Each test can hit at most one packed row. The upper and lower bounds match. This remains true for adaptive testers because the clean execution must distinguish all 80 alternatives.
- `augmented_certificate.json` uses a second packing of 17 primary rows disjoint from both probes 75 and 76. Adding the 22.0 row with support {75, 76} gives 18 disjoint rows. Dropping 22.0 and adding the 23.2 singleton also works. This directly proves that every optimum of size 17 omits both probes. The 18-probe witness meets every primary row and every differing release.
- `analyze.py --milp` minimizes the number of binary probe choices subject to hitting each detectable row, then maximizes the number of selected rows subject to at most one per probe. The provided witnesses are checked independently of floating-point optimization. Different optimal witnesses may be returned on other solver versions.
- For exact counts, remove repeated or redundant supersets of constraints and choose a remaining smallest support. Branch on its first selected probe in increasing ID order. Each branch excludes all earlier probes of that support, deletes all newly hit constraints, and solves the residual problem. This partitions the minimum suites without double counting. Only minimum-sized branches contribute. An independent recurrence chooses one probe from each disjoint packed row and checks all remaining constraints. Both counts agree.
- `probe_stats.csv` counts minimum suites containing each ID. The code cross-checks these frequencies by forcing each probe in turn and solving the residual problem. The sum of the frequencies must equal 17 times the number of suites. The matrix and packing witnesses can be checked in Lean. Generation of the observed cells, counts of optimal ties and transfer statistics remain Python computations.

## Transfer and controls

`folds.csv` trains separately with each family or module omitted. For each fold the budget equals the exact minimum training-suite size. We weight all distinct minimum training suites equally within that fold. Recursing over the same partition while carrying undetected held-out rows computes the full distribution of held-out totals. The minimum and maximum columns report the range across training-optimal ties. `first_hits` uses the first such suite in the recursion. `greedy_hits` uses the first k probes of the greedy training sequence.

The balanced baseline cycles through sorted (operator, expected bit) cells, choosing cases in reference order within each. The uniform baseline samples k distinct probes without replacement. For a row with d discrepancies among n probes the exact detection probability is 1 − C(n−d, k)/C(n, k). The code sums exact rational counts and converts to decimals for reporting. All columns use the same per-fold budget.

| Holdout and evaluation unit | Total | Mean minimum-suite hits | Greedy | Balanced | Uniform mean |
|---|---:|---:|---:|---:|---:|
| 7 families, mutant IDs | 80 | 60.56 | 61 | 41 | 45.35 |
| 7 families, novel patterns | 40 | 24.00 | 25 | 24 | 22.07 |
| 2 modules, mutant IDs | 80 | 52.20 | 53 | 35 | 38.94 |
| 2 modules, novel patterns | 45 | 22.04 | 25 | 17 | 22.71 |

Totals sum hits across folds. Family budgets were 15 or 16. Module budgets were 11 or 12. The novel-pattern rows drop any discrepancy set already present in training and count repeated held-out sets only once per fold. This sensitivity analysis weakens the raw advantage considerably. Holding out a module and counting novel patterns even reverses the comparison with uniform sampling. Training folds overlap. These are descriptive results on one artifact, without independent replication or a statistical claim of superiority.

`release_transfer.csv` applies the same analysis to the historical releases. For versions with no discrepancies, the zero represents a correct absence of detection. `summary.json` reports the main optima. None of the measured probe counts include the up-front cost of constructing the matrix, discovering which changes matter or maintaining the reference results. They do not measure developer hours or infer a repository-size exponent.


## Repeating schedules

Run `python3 rotation.py` to verify all budgets and the two archived sets of schedules. Then run `python3 write_lean_rotation.py --check` to compare the 18-probe schedule with [Calendar.lean](../../EditCost/Architecture/Calendar.lean). The reported 69-build period assumes stable requirements, equal probe prices, coverage of all 80 modeled changes on every build and eventual use of all 163 probes.

```sh
python3 choose_suite.py 18 0
python3 choose_suite.py 18 1
python3 choose_suite.py 19 0 --historical
```

The last command also covers every observed discrepancy in the ten other releases. Negative packing IDs refer to minus the one-based release row. Use a disposable checkout for the optional SciPy command `python3 rotation.py --solve`, since a different optimal witness can require refreshing the generated Lean file. All lower and upper certificates are checked without trusting the solver.
