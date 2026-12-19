# FeatBench feature-development panel

This is a secondary analysis of published feature-addition trials in [THU-Agent/FeatBench](https://github.com/THU-Agent/FeatBench/tree/8157fef1578ea61e76e651138a8faef5fb422f9d). These tasks ask for features in existing projects, complementing the issue-resolution panels. We did not run the agents or the repositories.

## Sources and scope

* [Dataset at the pinned commit](https://github.com/THU-Agent/FeatBench/blob/8157fef1578ea61e76e651138a8faef5fb422f9d/dataset/featbench_v1_0.json) provides release metadata and reference changes. There are 156 distinct task IDs and 25 distinct repository strings. Use these actual counts for this snapshot. The [paper by Chen et al.](https://arxiv.org/html/2509.22237v2) reports 157 and 27 in §3.4 and uses a different denominator in Table 4. These tables do not reproduce its original rates.
* [Processed evaluation results](https://github.com/THU-Agent/FeatBench/tree/8157fef1578ea61e76e651138a8faef5fb422f9d/paper_evaluation_results) contain four models evaluated under Trae-agent and Agentless. All eight files are used. Model labels are preserved from the log entries, including `deepseek-chat`, which the file names identify with DeepSeek V3.1.
* One evaluated ID, `coderamp-labs__gitingest-264`, lacks a task record and was excluded from all four Trae-agent configurations. The four Agentless result files contain only 154 or 155 of the 156 task IDs. We leave the six absent records out. A common eight-configuration acceptance panel can be made by retaining the 154 IDs present in all files.
* The benchmark selects real projects with executable feature and regression tests. Its authors impose additional selection criteria on eligible pull requests and testability. A compatible feature can be implemented with a different patch. Inference beyond this selected sample requires new data.

## Rebuild

Use the included CSVs offline or copy [fetch_features.py](../../../experiments/repositories/fetch_features.py) to a clean directory and run `python3 fetch_features.py` there. Only the standard library and internet access are required. Use Python 3.10 or later with assertions enabled. The script fetches nine public JSON files, about 376 MB in total, into `cache/`. It checks all SHA-256 digests, row identities, available diff counts, test set containment and success labels, then writes or replaces both CSVs. Raw issue text, source changes, evaluation messages and test identifiers are omitted from the summaries.

## Variables

Task table `tasks.csv`

* Join by `instance_id`. Repository, base commit, creation timestamp and release version are supplied by the benchmark. `problem_words` counts whitespace-separated fields in the natural-language request and `problem_chars` counts characters.
* The `gold_` and `test_` prefixes describe reference implementation and test patches, respectively. Paths are sorted, repository-relative and separated with the vertical bar. File counts include all supplied paths. Churn is additions plus deletions. Hunks count unified diff headers beginning with two at-signs and a space.
* The field `gold_missing_diffs` is zero except on `aws-cloudformation__cfn-lint-4103`, which has seven new files without diff text. All seven have line counts (2,792 additions each). That task's hunk count is a lower bound. Exclude this task in a sensitivity check. Reference patch statistics are retrospective.

Trial table `trials.csv`

* Each trial is indexed by `instance_id`, `agent`, and `model`. Different trials for one task are dependent. Model settings and token accounting may differ. Analyze within configuration and cluster by task or project.
* `resolved` is the reported binary success. Where detail is available, `feature_pass` is success on all feature checks (fail-to-pass, F2P) and `regression_pass` is success on all preservation checks (pass-to-pass, P2P). Both are required for acceptance. `f2p_expected`, `f2p_passed`, `p2p_expected` and `p2p_passed` count the trial's expected and passing test IDs. The extraction checks that each passing set is a subset of the expected set and that each stage's Boolean equals equality of those sets.
* `error`, `retest_error` and `retest_note` mark presence of those keys in the source. No success labels are overwritten. All 131 records with an error field were reported as unsuccessful without stage details. This includes 130 Agentless records and one Trae-agent record. Blank stage values indicate missing information. There are 31 Trae-agent records with a retest error, including the one lacking details, and 24 with a retest note. All were reported unsuccessful. Filter these flags for a sensitivity check.
* `total_tokens` is the positive count supplied by the authors. No individual Agentless trial in these files has a reported token count. Published group averages should not be used to impute individual records. Of 624 joined Trae-agent trials, 613 have counts, with 147 tasks having all four. All eleven missing counts were in unsuccessful trials. These counts measure recorded expenditure up to termination. They do not reveal an uncensored time to a valid patch.

Cross-run diagnostics are included in the trial file for post hoc auditing only. Each stage has the following fields.

* `same_suite` indicates whether the four Trae-agent configurations list identical expected test identifiers for that task and stage. `common_expected` counts the intersection of the four expected sets. `common_passed` counts the current trial's passes in that intersection. `shared_missed` counts common tests missed by all four. An observed miss can reflect execution, infrastructure or test-discovery issues. No omitted check is assumed to be a semantic bug.
* These fields are blank for Agentless and for all four Trae-agent trials on one task with incomplete stage detail. They use outcomes across models and must not be used as predictors available before an edit.

## Checks and caveats

| Panel | Tasks with four reports | Trials | Benchmark acceptances | Individual token counts |
| --- | ---: | ---: | ---: | ---: |
| Trae-agent | 156 | 624 | 139 | 613 |
| Agentless | 154 | 618 | 68 | 0 |

Trae-agent passed all feature checks 262 times. Of those, 123 missed at least one preservation check. Recomputing both stages on only common test IDs across four configurations for the 155 tasks with complete test data gives exactly the same 262, 123 and 139 counts. Excluding records with any error or retest flag leaves 121 such failures among 260 feature passes.

The loss rate is sensitive to project composition. Conan contributes 56 of 156 tasks and 72 of 123 feature-pass trials missing a preservation check. Removing Conan leaves 51 such trials among 170 feature passes. On 23 of the 155 tasks the four regression suites differ, and on 21 tasks with identical regression suites every configuration missed at least one identical check. Thus these data support a gap between two benchmark criteria. They cannot establish a causal regression rate or a universal exponent.
