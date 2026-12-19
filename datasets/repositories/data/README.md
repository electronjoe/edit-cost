# Public benchmark data for edit-cost analysis

These four CSVs summarize published runs of mini-SWE-agent. They contain task descriptors and numerical outcomes. No code, issues, prompt text, generated patches or model reasoning are reproduced. We did not re-run an agent or execute the benchmark patches.

| Split | Task file | Trial file | Tasks | Repositories | Model configurations | Calls | Accepted trials |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| SWE-bench Verified | tasks.csv | trials.csv | 500 | 12 | 11 | 282,053 | 3,923 of 5,500 |
| SWE-bench Multilingual | multilingual_tasks.csv | multilingual_trials.csv | 300 | 41 | 11 | 163,368 | 2,154 of 3,300 |

Within each split there is exactly one published record per task and configuration. Every configuration covers exactly the same IDs. All records including benchmark failures are retained. Join on `instance_id` within a split. Do not pair models between splits. The model lists, settings, agent versions and task populations differ.

## Pinned inputs

* [Verified task Parquet](https://huggingface.co/datasets/SWE-bench/SWE-bench_Verified/tree/78f471bf655a3137b2e8a75af1501690ec009ec3) and [benchmark description](https://www.swebench.com/verified.html).
* [Multilingual task Parquet](https://huggingface.co/datasets/SWE-bench/SWE-bench_Multilingual/tree/846e647b9f33c0b51b739d005d13d85493c9af09) and [benchmark description, Appendix A](https://www.swebench.com/multilingual.html). The overview says 42 repositories. The downloaded data and the appendix table give 41 distinct repository names. The appendix groups JavaScript and TypeScript together, giving eight categories for nine languages.
* [SWE-bench/experiments, Verified](https://github.com/SWE-bench/experiments/tree/40f164d5b8f1d249bf95a6df8b74b577fd8e519d/evaluation/verified) supplies the 11 entries with prefix `20260217_mini-v2.0.0_`.
* [SWE-bench/experiments, Multilingual](https://github.com/SWE-bench/experiments/tree/40f164d5b8f1d249bf95a6df8b74b577fd8e519d/evaluation/multilingual) supplies the 11 entries with prefix `20260213_mini-v2.0.0a0_`.
* For each prefix, append the exact `model` value from the trial table and use that directory's `per_instance_details.json`. The cohorts were chosen for complete blocks of same-prefix submissions with available per-instance measurements. The date is a submission label. It need not be the execution date.

## Rebuild

The CSVs are ready for offline use. For optional raw-data regeneration, copy [fetch_repairs.py](../../../experiments/repositories/fetch_repairs.py) into an empty directory, change to that directory, and run the following with public internet access. The only third-party dependency reads the original Parquet files. The script was tested with Python 3.12 and DuckDB 2.0.1. Keep Python assertions enabled.

```sh
python3 -m pip install duckdb==2.0.1
python3 fetch_repairs.py
```

The script checks SHA-256 for the 24 public inputs, verifies the complete task-by-configuration grid, compares net diff line counts to hunk ranges, and writes the four CSV files in the current directory. It also creates a local `cache` with public raw inputs. Existing CSVs in that directory are overwritten. A digest failure indicates that the cached bytes do not match the pinned source.

## Data dictionary

* `repo`, `base_commit`, `instance_id`, `created_at` and `version` come directly from the task record. Treat `version` as a string. It denotes a benchmark environment and is not necessarily a semantic version. `difficulty` is the Verified human estimate category, not elapsed time. Multilingual instead has the repository-level `language` from Appendix A.
* `problem_chars` counts characters in the original issue text and `problem_words` counts whitespace-separated fields. Neither represents tokens processed by the model.
* The `gold_` columns describe the supplied reference patch, and `test_` describes the accompanying test patch. The `paths` value is the sorted set of destination paths from Git diff headers, separated by a vertical bar. The `files` value counts these distinct paths, including non-source artifacts. The `hunks` count measures unified diff sections beginning with two at-signs and a space. The `added` and `deleted` counts include all added and removed lines in those sections including blank lines and comments. Their sum is `churn`. Renames count by destination. The code does not infer whether changes to a reference patch were all necessary.
* `fail_to_pass` and `pass_to_pass` are lengths of the benchmark's listed tests. For Verified only, `fail_paths` and `pass_paths` report explicitly identifiable Python test file paths in these IDs, and `fail_unparsed` and `pass_unparsed` count IDs without such a prefix. Of 1,516 fail-to-pass IDs, 1,152 did not parse. Of 60,136 pass-to-pass IDs, 23,143 did not parse. An empty path field does not imply zero checks. Prefer the independent `test_paths` for file analysis. Neither test count measures distinct semantic obligations.
* The only transformed trial field is `resolved`, converted from the reported Boolean to 0 or 1. It measures benchmark acceptance. `api_calls` is the reported number of model calls, a resource-use proxy. `cost` is the reported monetary cost and depends on model pricing and accounting. Two Verified costs were zero. Twelve Verified records and one Multilingual record report exactly 250 calls. Budget exhaustion and early stopping can affect both tails and failure rates.

At collection time we separately compared the 22 aggregate acceptance percentages, average calls and average reported costs with each source directory’s `metadata.yaml`. The values agree to reported precision.

## Interpretation

The unit of independent variation for issue-level features is the task, with further dependence within projects. Use clustered inference or task-level summaries, e.g. the mean log call count across configurations. Splits by task or repository avoid putting one run in training and another run of the same task in testing. Treat gold-patch and test features as retrospective measurements. Their use to predict effort for a new issue would require a separate localization or estimation method.

Calls count resources consumed before termination. They cannot estimate uncensored time to a correct edit from these records alone. More difficult tasks can lead to larger reference patches and more agent work, and even identical test outcomes can correspond to distinct costs. [OpenAI's February 2026 audit](https://openai.com/index/why-we-no-longer-evaluate-swe-bench-verified/) reports contamination and test-design limitations on Verified. Its audited subset intentionally oversampled difficult problems. The panel supports observational evidence about recorded runs. Causal claims about size, correctness or the performance of current systems require other evidence.
