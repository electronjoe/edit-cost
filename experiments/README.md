# Experiments

Start in the repository root with `python3 verify.py --only` followed by one or more study names. This leaves the reference tables untouched. Each study has its own guide for rebuilding earlier stages from upstream sources. Read those instructions before executing upstream code.

| Study | Observed material | Analysis and primary output |
| --- | --- | --- |
| [compatibility](compatibility) | 241 single-site edits and 11 versions of Python packaging | [Optimal probe counts](../datasets/compatibility/summary.json) and [periodic schedules](../datasets/compatibility/rotation.csv) |
| [repositories](repositories) | 233 source trees, 8,800 repair attempts and 1,242 feature attempts | [Prediction](../datasets/repositories/results/forms.csv), [search intervention](../datasets/repositories/results/index_summary.csv) and [connectivity sensitivity](../datasets/repositories/results/connectivity_summary.csv) |
| [landscapes](landscapes) | 408 executed feature variants on 17 tasks before exclusions | [Observed cases](../datasets/landscapes/cases.csv), [modeled costs](../datasets/landscapes/summary.csv) and [held-out decoding](../datasets/landscapes/holdout_summary.csv) |
| [repairs](repairs) | 2,941 generated variants of 31 QuixBugs programs | [Behavioral differences](../datasets/repairs/coverage.csv), [reconstruction costs](../datasets/repairs/summary.csv) and [reporting order](../datasets/repairs/order_summary.csv) |
| [traces](traces) | 2,000 public trajectories for four configurations, already part of the Verified panel | [Visibility and acceptance](../datasets/traces/stages.csv) and [associations](../datasets/traces/effects.csv) |
| [oracle](oracle) | Published ORACLE-SWE aggregates | [Cost per resolution](../datasets/oracle/portfolio.csv) and [compatible response tables](../datasets/oracle/witnesses.csv) |

The feature subset experiment and behavior reconstruction use observed outputs to define controlled decision problems. The optimal policy knows the candidate response table. Its trial count cannot be interpreted as an observed programmer or agent speedup.

For the failure reporting example, see [priority.py](landscapes/priority.py) and [codec.py](landscapes/codec.py). The first checks whether a single test order separates the known patterns. The second uses a full-set fallback for unfamiliar combinations. Neither tool replaces detailed logs.
