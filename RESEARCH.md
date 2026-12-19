# What must a correct edit rule out?

A repository may be consistent with many plausible descriptions of what an existing system is required to do. Call each description a **world**. A proposed edit may be acceptable in several worlds, and a world may permit several edits. An editor only needs enough evidence to choose an acceptable edit. If one patch works everywhere, identifying the world would be wasted work.

For an example, imagine adding a field to a wire format. Can an older client ignore the field? Must a proxy preserve it when forwarding a message? A contract could answer both questions, or a failed round trip could reveal the specific proxy that needs attention. The number of new lines is the same in each case.

## I · Separate the costs

[Round I](papers/The-Cost-of-a-Feature.pdf) models four units independently.

| Unit | Example | Where to look |
| --- | --- | --- |
| Read | Inspect an explicit fact in a directly addressable repository | [ReadOnce](EditCost/Foundations/ReadOnce.lean), [Graph](EditCost/Architecture/Graph.lean) |
| Behavioral probe | Check one configuration with a hidden exception possible anywhere | [Behavior](EditCost/Foundations/Behavior.lean), [Pairwise](EditCost/Information/Pairwise.lean) |
| Attempt | Submit a candidate patch under a fixed information budget | [Context](EditCost/Information/Context.lean), [Bridge](EditCost/Information/Bridge.lean) |
| Deployment | Pass through a sequence of legal intermediate configurations | [Staging](EditCost/Architecture/Staging.lean) |

Reading every explicit fact once gives a linear query upper bound when a full-information solver exists and computation is free. In contrast, for a clean system versus one possible hidden exception among $2^k$ configurations, a guaranteed clean decision requires testing them all. These are different observation models. [Visible](EditCost/Foundations/Visible.lean) separately translates a Boolean satisfiability question into a visible edit decision without asserting any running-time lower bound.

The [growth study](simulations/README.md) averages finite optimal costs over generated dependency histories. Choosing the original root, choosing a uniformly random target, and measuring the median over histories answer different questions.

## II · Distinguishing the alternatives

[Round II](papers/Edit-Cost-Research-II.pdf) asks what an editor can certify on a successful path. For a fixed reference answer, make a row for every alternative that violates it. A column is one possible observation. Select columns so that every row disagrees with the reference on at least one selected column. With static replies and known costs this yields a weighted covering problem. See [Obligations](EditCost/Information/Obligations.lean) for the assumptions and risk variants.

The [compatibility experiment](experiments/compatibility) makes this concrete. On a fixed corpus of 163 inputs, 80 Boolean-changing variants of a version comparison can be distinguished with 17 probes. Seventeen pairwise disjoint discrepancy sets certify that fewer probes cannot suffice. Every minimum suite misses the observed discrepancies of two historical releases. Adding probe 75 yields an 18-probe optimum for the augmented problem. [Measured](EditCost/Information/Measured.lean) verifies the finite certificate. Python links its masks to the measurements. Neither proves correctness outside this corpus.

The [search intervention](datasets/repositories/results/index_summary.csv) kept the issue and target fixed and added files from other repositories. A fourfold index moved the median reference-file rank from 6 to 21 on 63 feature tasks. The median stayed at 4 on 426 repairs. This measures an index rank, with no agent in the loop. In a separate [held-out project analysis](datasets/repositories/results/forms.csv), the size-only exponential model predicted mean log tokens for 147 features less accurately than the constant baseline. The dispersion of a completed patch is available only in hindsight.

## III · Pay for observations as you need them

[Round III](papers/Edit-Cost-Research-III.pdf) lets the editor interleave reads and proposals. Given live worlds $S$, action $a$ costs $c(a)$ and reply $r$ leaves $S_{a,r}$ possible. A terminal success has no continuation cost. For a fixed action menu and a fixed hidden world, the minimax recurrence is

$$
V(S) = \min_{a} \left(c(a) + \max_{r} V(S_{a,r})\right).
$$

Here $V(\varnothing)=0$. The maximum runs over continuing replies and is zero if there are none. Keep only actions whose continuing branches strictly shrink the live set. A full-set continuation would let us skip the action and use that continuation directly. If no policy can guarantee success, the cost is infinite. A known target still needs a successful submission. [Bellman.exact](EditCost/Foundations/Bellman.lean) proves the equivalent finite budget test.

### A tractable special case

Suppose every combination of the independent blocks is possible. Block $i$ has $w_i$ binary choices. A failed unit-price submission identifies one wrong block, chosen adversarially, with no further detail. An exact read of that block costs $R_i$. A correct full submission ends the game. The optimum is

$$
C = 1 + \sum_i \min\{R_i, 2^{w_i}-1\}.
$$

The terms price each block's unresolved alternatives. The final success is paid once. [Hybrid.direct_sum](EditCost/Accessibility/Hybrid.lean) also handles more general priced local observations. The expression changes if diagnostics give corrections, if choices are correlated or if one read resolves several blocks. [BundleTree](EditCost/Accessibility/BundleTree.lean) treats overlapping disclosures and nested validation.

### What growth requires

In the illustrative chain, adjacent choices stay coupled independently with probability $p$. Either a lookup or a correcting diagnostic at any site resolves its entire block for one unit. Write $d$ for the probability that both fail at a site. The pair may be dependent at a site, but pairs are independent across sites and independent of edges. Availability is known. A blind block of width $w$ costs $2^w-1$ and requires $w$ joint misses.

For fixed $0<p<1$, the mean of the worst-case cost is linear for $2pd<1$, quadratic at equality and exponential with base $2pd$ above it. The finite comparison is in [Backup](EditCost/Scaling/Backup.lean), with the earlier enumeration in [Chain](EditCost/Scaling/Chain.lean). The probabilistic interpretation and asymptotic argument are written proofs in the report, pp. 7–10. Neither parameter was fitted to a repository.

The [simulation](datasets/reliability/monte_carlo.csv) illustrates a serious measurement problem. At 128 sites with shared misses, the median was 27 actions. Even 50,000 draws missed the cases dominating the [exact expectation](datasets/reliability/exact.csv). Exponential mean cost can coexist with much smaller typical edits.

### Which experiments support which claims?

- [Feature subsets](experiments/landscapes) measure what actual tests distinguish. The masked decision games impose an artificial unknown orientation and perfectly informative reads. No timing advantage for interleaving appeared in the 288 priced comparisons.
- [Program reconstruction](experiments/repairs) found a strict advantage in 15 of 992 priced comparisons. [Palindrome](EditCost/Feedback/Palindrome.lean) checks one compressed ten-world instance in which three actions suffice with interleaving and four are necessary with all reads first.
- [Agent traces](experiments/traces) measure visible tool output retrospectively. Among 280 eligible multi-file runs, 268 displayed some reference code and 100 displayed text from every eligible hunk before the inferred first target write or termination. This distinction does not reveal whether an editor understood the code.
- [Reported interventions](experiments/oracle) illustrate why the success rates of four groups cannot identify which individual tasks needed both signals. [ArmBounds](EditCost/Foundations/ArmBounds.lean) gives sharp finite overlap bounds under stated assumptions.

The proposed engineering law still requires a prospective test. See the [conjectures](CONJECTURES.md), [experimental priorities](FRONTIER.md) and [verification scope](verification/README.md).
