# Research frontier

The next useful result is a controlled estimate of how much extra work an editor incurs for the **same requested change** under different information conditions. The following work is proposed. No treatment effects from these prospective studies are claimed.

## 1. Run a paired access and feedback experiment

Select tasks before inspecting their solutions. Freeze the base revision, feature tests, a separately authored preservation suite, the editor version, the time limit and a price schedule. Start with a backward-compatible format change whose older readers can be run independently. Use verified equivalent variants to manipulate unrelated repository volume. Treat changes in genuine compatibility obligations as a separate condition.

| Arm | Navigation | Failed trial |
| --- | --- | --- |
| B | Ordinary | Pass or fail |
| L | Ordinary plus a priced contract lookup | Pass or fail |
| T | Ordinary | A calibrated failing example |
| C | Ordinary plus the same lookup | The same example channel |

Use fresh workspaces and matched task and seed blocks. Counterbalance different tasks across people to avoid handing the same person a solution twice. Randomize order, log the available actions and prices, and keep the independent evaluator hidden.

Set a fixed budget before execution. Use independently accepted fraction and capped cost to acceptance as primary outcomes, charging the full budget to a failure. Record preparation, reading, implementation, test execution, review, infrastructure and amortized index maintenance separately. Report the distribution and the portfolio cost per accepted task. Preserve all four potential arm outcomes where the design permits. Estimate the interaction $(C-T)-(L-B)$ on one declared outcome scale at a time.

**Decision.** Use a pilot to fix a meaningful effect size, then determine sample size and preregister the comparison. Report project-level uncertainty and failures. If the information variables in [C1](CONJECTURES.md) do not help predict cost out of sample, investigate planning and coordination before expanding the scaling model.

## 2. Isolate the benefit of a routing diagnostic

Within tasks whose first failure can name a relevant location, add the restriction that reads must finish before the first trial. Keep the ability to submit, test and revise unchanged. Compare cost against the adaptive arm. Repeat with opaque feedback and with a noisy location hint. This tests [C2](CONJECTURES.md) without conflating the value of the hint with the ability to act on it.

## 3. Stress-test common failures and novel reports

For [C3](CONJECTURES.md), vary the overlap of outages while holding each channel's marginal miss rate fixed. Record how often a whole component is left blind. Use exact enumeration on small panels to assess tail estimates before extrapolating. For [C4](CONJECTURES.md), train on historical failures and evaluate later commits. Keep full logs, including infrastructure failures and unrecognized patterns. Use [the reporting tools](experiments/landscapes) to find concrete collisions.

## 4. Extend the formal model

| Open problem | Starting point | A useful result |
| --- | --- | --- |
| Correlated obligations | [Hybrid](EditCost/Accessibility/Hybrid.lean) | Bounds that degrade with specified constraints between blocks, with a counterexample to exact additivity |
| Partially informative access | [BundleTree](EditCost/Accessibility/BundleTree.lean) | A criterion for when interleaving is necessary if a document narrows rather than resolves a choice |
| Noisy or stale diagnostics | [Bellman](EditCost/Foundations/Bellman.lean) | A risk-bounded policy with an explicit observation model and a justified stopping rule |
| Irregular graphs | [Backup](EditCost/Scaling/Backup.lean) | Mechanize the vertex-weighted component identity in round III, p. 9, and identify sufficient conditions for a bounded mean charge per vertex |
| Sustained maintenance | [Reuse](EditCost/Architecture/Reuse.lean) | Include invalidation discovery, capacity constraints and the lifetime cost of trusted summaries |

For each extension, preserve a finite counterexample or small exact solver alongside the Lean statement. Record which assumptions allow a lower bound to apply to an actual editing tool.
