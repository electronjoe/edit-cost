# Open conjectures

These hypotheses connect the models to engineering practice. Their outcomes must be measured independently of the evidence used to predict them. None is a theorem about people or production coding agents.

## C1 · Unresolved choices predict cost across projects

At fixed request scope, a model using pre-edit candidate disagreements, contract lookup prices and diagnostic distinctions will predict capped cost to acceptance more accurately on unseen projects than a model using size, task description and editor identity alone.

**Test.** Compare held-out project errors and uncertainty using the same folds and budget. Freeze the candidates and prices before the editor starts. Exclude human reference patches, final test failures and the eventual set of touched files from the predictive features. Report the hindsight model separately.

**Evidence against.** The joint model consistently ties or loses to the baseline with sufficient precision to rule out an economically meaningful gain.

## C2 · Routing information changes when to read

A reversible trial that reliably identifies the relevant contract should make interleaving more valuable on tasks with many plausible locations and an inexpensive decisive read. The effect should shrink under opaque rejection.

**Test.** Cross the timing restriction with the diagnostic type, keeping the visible code and trial price fixed. Count accepted submissions, read cost and testing time. The [switch theorem](EditCost/Accessibility/Switch.lean) motivates the design. A useful negative control is the [feature panel](datasets/landscapes/summary.csv), where the timing advantage vanished in the modeled comparisons.

**Evidence against.** No positive interaction on independently selected routing tasks after confirming that the diagnostic identifies the relevant location and the targeted read resolves it.

## C3 · Shared blind spots shape the upper tail

At matched marginal reliability, systems in which missing documentation and uninformative diagnostics concentrate on the same interacting requirements should have more high-cost failures.

**Test.** Cross independent and shared omissions with a controlled width ladder. Keep each channel's availability rate fixed. Collect survival curves and quantiles, including failures. Distinguish correlations within one site from outages across many sites.

**Evidence against.** With coupling and omission rates confirmed, changes in overlap produce no reproducible change in the upper tail. A finite sample alone cannot identify an asymptotic exponent.

## C4 · The first reported failure affects repair efficiency

When only one failure can be shown, placing historically more discriminating failures first may improve correct repairs per budget on future changes.

**Test.** Freeze the test inventory and price. Compare original order, random order, rarity order, full reports and a guarded decoder. Train only on prior commits. Evaluate with separate preservation tests. Track collisions, deferrals and the cost of calibrating and maintaining the order.

**Evidence against.** The apparent advantage disappears outside the calibration window or is offset by additional wrong edits, review or infrastructure cost. An exact decoder on yesterday's patterns offers no guarantee on novel patterns.
