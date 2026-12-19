# Reconstructing an unknown legacy behavior

The study tables are in [datasets/repairs](../../datasets/repairs). For an isolated replay from the repository root, run `python3 verify.py --only repairs`. Individual analysis scripts overwrite derived tables.

## What is observed

We executed [QuixBugs](https://github.com/jkoppel/QuixBugs/tree/4257f44b0ff1181dedaedee6a447e133219fcebf) at commit `4257f44b0ff1181dedaedee6a447e133219fcebf`. The 31 Python programs with JSON cases are included. Nine graph-based programs without those case files are outside scope. The archive is pinned by SHA-256 in `collect.py`. No upstream implementation or test text is bundled. For a distinct study of actual Java repair patches, see [Ye et al., 2021](https://arxiv.org/abs/1805.03454).

For each supplied corrected implementation, generate distinct syntax variants by changing a single site. The operators include comparison, logical, arithmetic and aggregate substitutions, changing literals, negating branches, swapping arguments, substituting a locally occurring identifier, removing a slice bound and replacing a return expression. The collection script gives the complete rules and a fixed seed per program. These are controlled perturbations of the corrected implementation. They are not historical patches or real coding-agent proposals.

We compared the variants with the corrected Python program at retained upstream inputs, then tried fresh deterministic inputs produced by program-specific generators. Each generated input differs from the upstream inputs for that program. The generators aim to exercise small instances. They do not certify every documented precondition. We used exact output equality after converting generators and tuples to lists and normalizing integral floats. The two upstream sqrt labels differing literally from the corrected output illustrate this distinction. A discrepancy means a change in observed behavior. Some alternatives can be equally valid implementations.

A probe stops at 80,000 line events in the subject, on an exception, or for oversized results. The reference did not complete 10 of 242 upstream cases within these rules and 25 of 1,904 generated ones. The retained counts are 232 and 1,879. The reference excluded several expensive recursive cases and some combinations on which wrap did not progress. Each supplied buggy implementation differed at least once from its correction, counting errors and cutoffs as differences.

Of 2,941 variants, 161 reproduced every retained upstream response. Of those 161, 48 differed on additional inputs across 13 programs. There were 39 ordinary response differences with no exceptional result, and nine variants that encountered an error or cutoff. This is a finite-corpus check. Agreement over the corpus does not establish semantic equivalence. These are counts of syntactic alternatives with overlaps. The separate reconstruction experiment below uses the extra inputs as part of the task, so they are no longer held out in that experiment.

## What is modeled

An editor must reproduce an unknown existing behavior, e.g. during a migration. We deliberately hide which row of the measured output matrix is the desired legacy behavior. The planner knows every candidate's response row and assumes any one could be the target. It can submit only those candidates. Any world previously ruled out remains available as an experimental proposal. No planner is asked to rediscover the supplied correction while being told it is correct.

In the main selection, retain the reference plus up to nine distinct response rows from variants that return on every input, with each top-level output type in the set of top-level types returned by the reference. Rank by the number of retained upstream cases matched. Break ties by SHA-256 of the AST dump. This is deliberately favorable to near misses and makes exact search inexpensive. There are 300 total rows across 31 games. Twenty-eight programs have ten rows. The remaining three have four, seven and nine. The family size limit constrains the possible costs. The selection and the equal weights in one objective are modeling decisions, not measured frequencies.

A submission costs one and succeeds only on exact response agreement over the full retained corpus. Four failure channels return only rejection, the first mismatched input index, every mismatched index, or the first mismatched index and the target output there. The order is original upstream inputs then fresh ones. A direct read obtains the target response at one chosen input. Reads may be unavailable, restricted to upstream inputs, or available on the whole corpus. Four relative prices are 0.25, 0.5, 1, 2. A successful final proposal is always required. Computation, proposal generation, and providing richer diagnostics cost nothing extra.

### Exact results

Mean across 31 per-program optimal worst-case costs when a read costs half a proposal.

| Feedback | No reads | Upstream reads | Any read |
| --- | ---: | ---: | ---: |
| Rejection | 9.677 | 2.903 | 2.016 |
| First index | 5.548 | 2.242 | 2.016 |
| All mismatch indices | 3.065 | 1.968 | 1.871 |
| First index with target value | 2.548 | 2.065 | 1.968 |

At half-price full access, the first index added no worst-case saving in any of the 31 primary games. At equal prices it worked jointly with reads to beat both single interventions in seven programs. For example, in get_factors the four costs are 10 with neither intervention, 7 with first index only, 4 with full reads and opaque rejection, and 3 with both. The choice of output matrix and test order matters. In the hash-based alternative the first index retains a small benefit even at half price.

For each live candidate set S, enumerate all permitted actions. A nonterminal reply yields the subset producing it. Skip actions with a nonterminal reply retaining all of S. For worst case, minimize action price plus the maximum of successor costs, using zero for an empty maximum. For a uniform prior, independently minimize price times |S| plus the sum of successor totals, then divide the initial total by the number of worlds. A singleton costs one submission. The numerical implementation uses integer quarter-units. The staged ablation solves proposal-only continuations first, then allows adaptive reads until the first proposal, after which only proposals are available. In 15 of 992 priced comparisons across five programs, interleaving strictly improved the worst-case optimum. In five comparisons across three programs the uniform optimum improved. These dependent comparisons do not measure prevalence in software development.

### Verified case

For next_palindrome there are ten worlds numbered 0 through 9 and 69 inputs. Columns 0, 4, 5 and 65 represent all informative equality partitions. Compared with row 0, rows 1–4 first differ on input 65, row 5 on input 5, rows 6–7 on input 4 and rows 8–9 on input 0. In each case, the output at the first disagreement distinguishes all remaining possibilities. With first-index feedback and equal costs, submit 0. If it fails, read the target value at the named input, then submit the uniquely matching row in that group. This takes at most three actions. The best read-before-submit strategy needs four. Reads 65, 4 and 5 identify the row, then one proposal completes the task.

The two lower bounds and upper strategies are checked in `EditCost/Feedback/Palindrome.lean`. The model represents repeated or equivalent input partitions once. The checker compares all 69 access partitions and 100 target/proposal responses to this compression up to relabeling, verifying the Lean source hash when the file is present. The correspondence and source extraction run in Python, outside the Lean kernel.

## Reproduction

From this directory run with assertions enabled in CPython 3.12.16. All four use the bundled data and standard library directly.

```sh
python3 analyze.py
python3 staging.py
python3 check.py
python3 order.py
```

For a separate source replay on Linux use an isolated environment. This command downloads and executes the pinned third-party Python code and its mutations. It does not install packages.

```sh
work=$(mktemp -d)
python3 collect.py "$work/quixbugs.tar.gz" "$work/observations"
cmp ../../datasets/repairs/matrix.json "$work/observations/matrix.json"
```

### File guide

- `matrix.json` stores observed equality labels per column including the original defect. Zero is the reference response, positive labels identify other outputs within the column, −1 is an error or cutoff and −2 indicates an omitted observation after disqualification. The input IDs in used and retained are zero-based indices in the source and generated corpora. Source lines are one-based and offsets zero-based. `coverage.csv` summarizes these outcomes.
- `active.json` contains the primary rows in stable order. `values.csv` reports costs by program and `summary.csv` averages programs equally. The selection field is closest for primary, hash for AST hash ordering, half for at least half of upstream cases matching, passing for all upstream cases matching and flipped for reversed input order. Flipped retains only no reads and full reads. Every sensitivity set uses the main ten-row cap. A game with one row costs exactly one.
- `interaction.csv` gives the saving from a channel over opaque rejection with and without access. The hybrid_extra column compares the joint policy with the better single intervention at that price. `staging.csv` contains the ordering ablation. The submit_first column forces only the first proposal before permitting arbitrary adaptive choices. `check.py` independently solves 1,116 primary priced and no-read games via memoized recursion over explicit subsets. It checks both objectives against the bitset solver.

## Reporting order as a transfer check

Run `python3 order.py` from this directory. The script regenerates `order.csv` and `order_summary.csv` from the active rows, using only the Python standard library. All games in this comparison have no direct reads. The entire test panel runs and a complete proposal always costs one. Change only which mismatch is reported when a proposal fails. For every reporting rule we optimize the policy anew, retaining access to all proposals and counting final success. The observed outcomes are fixed. These are exact conditional game values, apart from the random-order control which averages 128 exact values per program.

For a global ordering, count the ordered pairs of behaviors with different outputs at each input. For a proposal-conditioned ordering, count how many possible targets differ from that proposed row at each input. For both rules report the first disagreement in ascending count order. Ties use the original input index. Common-first reverses the score while retaining index order on ties. Scores do not use which target is actually hidden. A deterministic function of the proposal and the complete mismatch mask cannot provide more information than the mask. The solver checks this lower bound.

| Reporting rule | All 31 | 25 with disjoint calibration available |
| --- | ---: | ---: |
| Original index order | 5.548 | 5.280 |
| Random order, uniform over input permutations | 5.901 | 5.636 |
| Global rare first, using target panel | 3.806 | 3.520 |
| Global common first, using target panel | 7.323 | 7.240 |
| Proposal-conditioned rare first, using target panel | 3.613 | 3.320 |
| Global rare first, using disjoint calibration | 4.742 | 4.280 |
| Global common first, using disjoint calibration | 6.032 | 5.880 |
| Proposal-conditioned rare first, using disjoint calibration | 4.452 | 3.920 |
| All mismatching indices | 3.065 | 2.760 |

Each number is the unweighted mean of per-program optimal worst-case submissions. With the active panel used to set the order, global rare first improved 24 games, tied seven and worsened none. It reached the full-mask optimum on 11. Conditioning on the proposal improved 26, tied five and matched the full-mask optimum on 15. Aggregate gap closed is summed saving versus original order divided by the original-to-full gap. Those fractions are 54/77 and 60/77. This is an exploratory transfer from a different patch study in this round, without a preregistered ranking hypothesis.

### Disjoint calibration

For each program take distinct complete response rows from all type-compatible variants, dropping any that equal any active row over the whole corpus. The global calibration order uses only ordered pairs within this disjoint collection. Its order is fixed across every proposal. The proposal-conditioned alternative compares the submitted row against the disjoint collection. The planner still knows the active candidate behavior table for optimal decisions. This tests transfer of the ordering heuristic on the same inputs and programs. It cannot establish how well a policy chosen without the candidate table will transfer to new code.

The disjoint sets contain 430 rows in total. Require at least two to calibrate. Five programs have none and one has a singleton. On those six, use original order for both rules. The 25 calibratable programs contain 429 pooled disjoint rows. Global calibration improved 14, tied 11 and worsened none on those 25. The resulting 25/63 gap closure is smaller than 44/63 when the active panel itself is available. Proposal-conditioned calibration closed 34/63. Moving calibration columns with no observed disagreement to the end leaves both mean costs unchanged. The relaxed calibration sensitivity includes all nonexceptional output types after removing active rows. The random control samples 128 fixed input permutations per program, and each sample is shared by all proposals. These costs count complete submissions. We did not measure time, incremental test execution or agent behavior.
