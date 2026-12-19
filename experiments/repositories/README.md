# Repository structure, search and agent outcomes

The repair panel includes 5,500 Verified and 3,300 Multilingual attempts. The feature panel includes 1,242 trials. These are published outcomes and the units differ across panels. See the [repair data dictionary](../../datasets/repositories/data/README.md) and [feature data dictionary](../../datasets/repositories/features/README.md). The original panel labels `data` and `features` remain in the [tables](../../datasets/repositories).

From the project root run `python3 verify.py --only repositories` to regenerate 19 tables in a temporary checkout from the frozen observations, workspace interventions and graphs. Direct calls to the scripts overwrite results.

## Reading the results

* `design.md` identifies the initially selected repair analyses. The further feature analyses, model comparisons, workspace intervention and connectivity stress test are exploratory. They are not externally preregistered. No causal coefficient for humans or agents is inferred.
* `panel.py` computes the repair comparisons in `associations.csv`, `groups.csv`, `prediction.csv` and task predictions. `features.py` generates `forms.csv`, `feature_rates.csv`, `slopes.csv`, `feature_effects.csv`, `sensitivity.csv` and predictions. In these results “tokens” denotes a task mean of natural log tokens and “log1p_calls” a task mean of natural log of one plus model calls. The rate tables have untransformed medians. To interpret a log outcome coefficient b, use 100 times (exp(b) minus one). A doubling of a predictor entered on a base-two log scale is a one-unit change. Project bootstrap intervals use a fixed random seed, within-group demeaning, resampling entire projects and a pseudoinverse. They are descriptive with few clusters. Task-level folds are held out by entire project. The large number of model comparisons makes selection optimism possible.
* `workspaces.py` reproduces a paired intervention in search indexes. It checks each original rank against the independent graph extraction. The query words are distinct lowercased identifier-like tokens with at least three characters. We score matching terms by squared natural log of (1 + number of documents)/(1 + term document frequency). Ties break by repository and path. Foreign files come from one largest available tree per project with deterministic ties and exclude the home repository. Each of 489 mapped single-file tasks has 32 nested draws without replacement at 2× and 4×. There is no agent in this experiment. The scope control simply restores the original corpus and rank. `index_summary.py` reads all 31,296 interventions from `results/workspaces.csv` and reports rank changes and sensitivity in `index_summary.csv` and `index_by_repo.csv`.
* `datasets/repositories/data/networks.json.gz` contains sorted numeric undirected edges per source snapshot, with vertices numbered by sorted path. Imports are treated as undirected only for the stress test. `connectivity.py` uses 257 coupled realizations per snapshot at a hypothetical p of 1/7. We compare all edges, closing the edges incident on one maximum-degree vertex, and closing the same number of uniformly random distinct edges. Ties among vertices break by path. The variable measured is maximum component size, equal to log₂ clean cost under the disjoint-block assumptions. Averaging widths differs from averaging implied raw costs. Neither edge independence nor this rate nor the cost of installing a contract is inferred from the code.

## Optional raw-data reconstruction

Use a disposable Linux checkout with CPython 3.12, the root requirements, DuckDB 2.0.1 and network access. Run from the repository root. The script paths below are absolute where the current directory changes. Raw data are large. Source trees are parsed as data, without importing the projects. Keep assertions enabled. The workspace intervention requires a process start method supporting fork.

```sh
set -eu
s=$PWD/experiments/repositories
d=$PWD/datasets/repositories
w=$(mktemp -d)
(cd "$d/data" && python3 "$s/fetch_repairs.py")
(cd "$d/features" && python3 "$s/fetch_features.py")
cp "$d/data/archives.csv" "$w/verified.csv"
cp "$d/features/archives.csv" "$w/features.csv"
python3 "$s/snapshots.py" "$w/verified"
python3 "$s/snapshots.py" "$w/features" --features
cmp "$w/verified.csv" "$d/data/archives.csv"
cmp "$w/features.csv" "$d/features/archives.csv"
python3 "$s/graphs.py" "$w/verified" "$d/data/cache/tasks.parquet"
python3 "$s/graphs.py" "$w/features" "$d/features/cache/featbench_v1_0.json" --features
python3 "$s/workspaces.py" "$w/verified" "$w/features" "$d/data/cache/tasks.parquet" "$d/features/cache/featbench_v1_0.json"
python3 "$s/export_graphs.py" "$w/verified" "$w/features"
python3 verify.py --only repositories
```

Source archives may be repackaged. Review byte differences and commit IDs before accepting a changed manifest. The feature panel uses exact task bases. The Verified panel uses one shared tree per project and version band, chosen by earliest request time then ID. Imports can miss dynamic dispatch and overstate dependencies through initializers. One Verified file fell back to no outgoing edges on parse failure. Neither import edges nor changes in a search index establish the semantic obligations of an edit.
