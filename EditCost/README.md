# Lean proof guide

From the project root, run `lake build` to compile. Use `python3 verify.py --only lean` to also check the theorem inventory, audit axiom dependencies and replay the compiled proofs in a fresh Lean environment. The library entry point is [EditCost.lean](../EditCost.lean). Import a single file as in the following example.

```lean
import EditCost.Accessibility.Switch

#check Switch.adaptive_iff
#check Switch.staged_iff
#check Switch.blind_iff
```

Names beneath the module path use the original namespaces. The [round map](../verification/modules.tsv) and [theorem inventory](../verification/theorems.tsv) connect the reports to these files.

## Foundations

- [ReadOnce](Foundations/ReadOnce.lean) proves a certificate condition and a linear upper bound on directly addressed reads. [Behavior](Foundations/Behavior.lean) instead allows a hidden behavioral exception.
- [Visible](Foundations/Visible.lean) reduces a Boolean formula question to an edit decision. [Certificates](Foundations/Certificates.lean) handles multiple acceptable decisions in a world.
- [Bellman](Foundations/Bellman.lean) reduces arbitrary finite winning policies to a bounded recurrence. [ArmBounds](Foundations/ArmBounds.lean) studies what marginal intervention outcomes can establish about joint outcomes.

## Information

- [Context](Information/Context.lean) trades binary observations against equality-only proposals. [Bridge](Information/Bridge.lean) combines the tradeoff with random growth histories.
- [Obligations](Information/Obligations.lean) treats weighted observations and risk. [Measured](Information/Measured.lean) instantiates a finite compatibility problem from Python-generated masks.
- [Blocks](Information/Blocks.lean), [Pairwise](Information/Pairwise.lean), [PairSharp](Information/PairSharp.lean) and [SparsePairs](Information/SparsePairs.lean) bound observation budgets with constrained interaction structure.

## Accessibility

- [Routing](Accessibility/Routing.lean) separates finding the relevant context from resolving it. [Hybrid](Accessibility/Hybrid.lean) interleaves priced reads with whole-patch submissions.
- [Bundle](Accessibility/Bundle.lean) and [BundleTree](Accessibility/BundleTree.lean) allow overlapping disclosures and navigation. [BundlePrices](Accessibility/BundlePrices.lean) proves a family with arbitrarily poor greedy purchasing.
- [Switch](Accessibility/Switch.lean) establishes a gap between staged and adaptive information acquisition. [Value](Accessibility/Value.lean) compares the value of access under different feedback rules.

## Feedback

- [Diagnostics](Feedback/Diagnostics.lean) proves an additive failure law. [Parallel](Feedback/Parallel.lean) takes a maximum with simultaneous replies. [Mean](Feedback/Mean.lean) studies integer-weighted worlds under ordered failures.
- [Palindrome](Feedback/Palindrome.lean) proves three versus four actions for a compressed empirical example. [Priority](Feedback/Priority.lean) characterizes when an ordered first failure distinguishes every known pattern.

## Architecture

- [Graph](Architecture/Graph.lean) separates graph padding from changes to required context. [Staging](Architecture/Staging.lean) compares migrations allowing one or two simultaneous switches.
- [Hierarchy](Architecture/Hierarchy.lean) composes nested validators. [Reuse](Architecture/Reuse.lean) charges for reusable summaries under known invalidation.
- [Rotation](Architecture/Rotation.lean) proves the packing bound for test schedules. [Calendar](Architecture/Calendar.lean) certifies a 69-build period at 18 probes per build.

## Scaling

- [Growth](Scaling/Growth.lean) and [Histories](Scaling/Histories.lean) count single-parent histories. [TwoParents](Scaling/TwoParents.lean) studies a two-parent transition. [Targets](Scaling/Targets.lean) averages over target birth times.
- [Chain](Scaling/Chain.lean) computes finite weighted charges. [Frontier](Scaling/Frontier.lean) handles a finite exploration process, [Capped](Scaling/Capped.lean) incorporates read prices and [Backup](Scaling/Backup.lean) compares joint-miss recurrences. The probabilistic reduction and irregular-graph interpretation are discussed in [the research guide](../RESEARCH.md).

See [verification](../verification) for where computation, data extraction and mathematical arguments outside the Lean kernel enter the results.
