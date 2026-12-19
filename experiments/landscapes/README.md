# Feature changes and the information in a failure

The study tables are in [datasets/landscapes](../../datasets/landscapes). For an isolated replay from the repository root, run `python3 verify.py --only landscapes`. Individual analysis scripts overwrite derived tables.

## Try the reporting tool

From the repository root run the following with Python 3.12. These commands use derived data and the standard library.

```sh
python3 experiments/landscapes/priority.py --task encode__starlette-2815
printf '[[1,2],[1],[1,3],[]]\n' > reports.json
python3 experiments/landscapes/priority.py --input reports.json
```

Give one array per complete run. Use unique stable integer or string test IDs of a single type. An empty list denotes a pass. Handle timeout, infrastructure and collection errors separately. Up to 900 distinct nonempty patterns are supported in this example. Preserve the original logs. Restrict calibration to past runs and score the decoder on unseen future reports. Monitor exact report reconstruction, unknown labels, fallback and the fraction of held-out reports colliding with a familiar label. A familiar first test can conceal a new combination.

* If `lossless_priority` holds, put tests in the order `priority` and use `decoder` to recover the known failure set from its first hit. When it fails, `obstruction` is a family with every occurring test shared by two or more patterns.
* `injective_selector` permits choosing a different representative after seeing the whole set, via a bipartite matching. `selector` stores the codebook. A nonempty `hall_obstruction` contains more patterns than distinct usable test IDs. The selector can reduce displayed data only. The cost of running tests is separate.
* `fallback_rare_first` is a heuristic, ordered by count of reports including the test. A count-weighted order need not give the exact separation achieved by peeling distinct patterns. In the study, report IDs put feature cases first then sort lexicographically within each category. Equivalent tests are compressed for permutation enumeration, with multiplicity retained for random order weights.

## Empirical inputs

The [FeatBench archive](https://github.com/THU-Agent/FeatBench/tree/8157fef1578ea61e76e651138a8faef5fb422f9d) supplies real Python feature changes, tests and pinned base commits. We chose 17 tasks for local execution and variation in patch structure. The sample is purposive. It excludes many projects that are expensive to install. We use our own subset protocol and dependency versions. These results do not reproduce the benchmark's official scores.

`run_cases.py` verifies base hunk context, always installs the test patch and includes only .py implementation changes. Allocate a group to each source file then split the file with the most hunks per group until there are five groups or one per hunk. Hunk ranges within files are contiguous. Group membership is fixed across subsets. Bit i includes group i. Use named FAIL_TO_PASS cases and up to 24 evenly spaced names from sorted PASS_TO_PASS excluding duplicates, in the named test files. Expand parameterizations through pytest. `observe.py` records outcomes for selected items. `extract.py` keeps instances passing on the full patch that are not skipped on the base. Retained preservation instances must pass on the base. A missing or nonpassing comparison item is a failure. No collected tests with exit 2 or 4 gets a distinct error report [-1]. Timeout gets [-2]. We require differing endpoints and exclude any task with any timeout. Eight timeouts on aiogram 1670 excluded its entire 32-row table. The 16 remaining tasks contain 376 subsets. All 16 base and 66 passing subset reruns matched per-case statuses and exit codes. We did not repeat every failing intermediate.

`observations.json` contains the derived data, without raw code. Each task has a zero-based file ID per group, hunk counts, case counts and an array of failure-ID lists indexed by subset integer. `cases.csv` and `repeats.csv` summarize outcomes. `solve.py` creates a synthetic game. A hidden orientation m and proposal g index the observation g XOR m. A read returns the hidden orientation of one group or all groups in one file. This removes the trivial always-choose-full solution. Knowledge of outcomes and perfect reads is deliberately strong. Values describe optimal worst-case expenditures in that game. `check.py` independently checks them. `order.py` tests changing only the displayed failure. `priority.py` produces witnesses for exact separation and checks every family on three test IDs. No claim of time savings or real-agent improvement follows.

## Optional reconstruction from upstream

This executes third-party programs. Use an isolated disposable environment without secrets. Use a new empty cache. Download in a preparation environment, then disable outbound network during execution. The socket guard in the pytest plugin is a convenience only. The dependency snapshots are an aid to reconstruction on x86-64 Linux with CPython 3.12.16. They describe the installed packages and layers, including some incidental scientific packages. They are not a hermetic image or a guarantee of future availability.

```sh
cd experiments/landscapes
w=$(mktemp -d)
python3 fetch.py "$w/input"
python3 -m pip install --no-deps -r scientific.txt
for layer in more base add extra mesa leg
do
  python3 -m pip install --no-deps --target "$w/$layer" -r "$layer.txt"
done
layers="$w/more:$w/base:$w/add:$w/extra"
run_panel() {
  env PYTHONPATH="$1" python3 run_cases.py "$w/input/tasks.json" "$w/input" --cache "$w/cache" --stage "$2" --timeout "$3" --ids "${@:4}"
}
for stage in all passing
do
  run_panel "$layers" "$stage" 40 2501 2671 2810 2815 2732 1469 1474 1651 1685
  run_panel "$layers" "$stage" 130 9369 9526 9965 9079 9885
  run_panel "$w/leg:$layers" "$stage" 40 1594
  run_panel "$layers:$w/mesa" "$stage" 40 2296
done
run_panel "$layers" all 40 1670
python3 extract.py "$w/cache"
python3 repeat.py "$w/cache"
```

Use Bash for this optional recipe in a disposable checkout. The extraction step writes to datasets/landscapes. The study ran endpoints before most intermediate subsets, used a longer budget for xarray intermediates and reused completed runs. Timing, wheel versions, plugins, archive byte changes and local resources can change the resulting panel. Compare the new cases.csv, repeats.csv and observations.json to a pristine copy before rerunning the solvers. For exact offline replay use the supplied measurements.

## Hold out a whole edit group

Run `python3 experiments/landscapes/holdout.py`. For each of the 66 binary group decisions, train on variants with that bit absent and test those with it present, then reverse. Omit passes and collection errors. There are 132 directed splits and 1,460 predictions of 302 distinct failing variants. A variant recurs once for every group in its task. This is a within-task stress test, without a planner and without independence between predictions. It does not simulate time or chronological change.

The unguarded decoder receives the first ID. If all training sets with that first ID were identical, it returns that set, otherwise it defers. Unseen first IDs also defer. With rare-first, unseen test IDs get zero frequency and sort first. Ties preserve feature/name order. Peel orders are inferred using only seen IDs with unseen tests appended. For an obstruction use rare-first on all IDs. These choices affect the likelihood of seeing a new label. The test inventory is known. `holdout_summary.csv` gives pooled counts and the unweighted mean of within-task rates. The benchmarks are the finite observed failure sets. The experiment was exploratory.

## Lossless variant with a full-report fallback

Run these commands from the repository root. Each input is an array of arrays of test IDs. Use one type of ID and one stable test inventory per codebook. Use empty arrays only for passes. Keep infrastructure events on their own channel and retain all complete logs.

```sh
cd experiments/landscapes
printf '[[1,2],[1],[1,3],[]]\n' > train.json
printf '[[1,2],[],[1,4]]\n' > future.json
python3 codec.py train train.json > book.json
python3 codec.py encode book.json future.json > message.json
python3 codec.py decode book.json message.json
```

`codec.py` constructs a maximum-cardinality matching on distinct training reports and true IDs. Each matched report can send one ID. Unmatched and new reports send a tagged full set. Empty reports have their own tag. Decoding checks the codebook digest. Train only on historical runs. The server must see all failures. A missing codebook requires the original report. This is an example transport representation for failure sets. It drops order and duplicates by design. It does not send diagnostics, durations, stack traces or expected values. Do not discard those records.

`codec.csv` measures the number of raw test-ID occurrences transmitted under this protocol. It counts neither tags, dictionary storage, version hashes nor log contents. It compares to listing all IDs, without a general compression baseline. A code identifying each entire known set could dispense with the requirement to send a meaningful failing ID. The digest is a version check only. A clean replay validates every decoded set against the original.
