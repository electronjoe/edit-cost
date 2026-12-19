# What four intervention arms can establish

The study tables are in [datasets/oracle](../../datasets/oracle). For an isolated replay from the repository root, run `python3 verify.py --only oracle`. Individual analysis scripts overwrite derived tables.

This is a secondary calculation using Kenan Li et al., [ORACLE-SWE, version 2](https://arxiv.org/abs/2604.07789v2). The paper studies SWE-agent with a 120-step limit on issue resolution. We did not run these agents. Its [public dataset card](https://huggingface.co/datasets/SWE-bench-Live/ORACLE-SWE/tree/e1fdc487a0282b2cd2a4af67693599a750cd977c) describes examples of ground-truth signals. We found no matched four-arm output panel in that release or the [public code tree](https://github.com/njukenanli/ORACLE-SWE/tree/b1d02363e704a43b47d305764cc67743bd5852ff).

## What was measured

We used the two benchmark and model pairs reported for the location plus reproduction intervention in [Table 4, page 14](https://arxiv.org/pdf/2604.07789v2#page=14). The other three arms in each panel come from [Figure 4, page 6](https://arxiv.org/pdf/2604.07789v2#page=6) for success, and [Figures 8 and 9, page 13](https://arxiv.org/pdf/2604.07789v2#page=13) for steps and API cost. The [paper, sections 3 and 4](https://arxiv.org/html/2604.07789v2), defines interventions and filtered benchmark sizes. We excluded the cumulative curve and the separate two-stage validation. The two panels have different tasks and different models. No pooling or claim of an effect attributable to only the model is warranted.

* B is ordinary exploration without injected oracle information.
* L adds the file, enclosing scope and approximate region from the reference edit.
* T adds the reproduction test source, commands, required names and runnable test patch. This reveals requirements as well as enabling execution feedback. It differs from providing regression tests.
* C provides L and T together.

The displayed success rates in order B, L, T, C were 23, 40, 56, 64.9 percent on Verified with GPT-4o and 20, 26, 54, 80.0 percent on Pro-Python with GPT-5-Thinking-Medium. The difference (C − T) − (L − B) is −8.1 and +20.0 percentage points. Rounding to the nearest printed unit could move either estimate by up to 1.55 points. This does not measure sampling or rollout uncertainty. Figure 4 reports three runs per baseline and single intervention. Table 4 does not supply the paired outcomes needed to estimate the covariance or establish task-level responses.

Adding location to reproduction increased mean steps in both panels, by 2.6 and 5.6. The average dollar cost per benchmark resolution across an attempted portfolio moves from about $2.21 to $1.83 on Verified, and $1.04 to $1.13 on Pro-Python. Divide mean API spend on all attempts by the resolved fraction. This ratio charges failed attempts but cannot estimate what retrying a specific task costs. The prices omit the expense of acquiring the oracle information. They use the authors' accounting, not current API prices. More success need not improve cost per resolution.

## What is and is not identified

Imagine a common population of N tasks with fixed randomness and four binary potential outcomes each. Let B,L,T,C also denote their four marginal success counts. Let J count combination successes that fail both single arms. These cases need not fail baseline unless we assume monotonicity.

If at most q baseline successes fail at least one single arm, an exact attainable range over all compatible joint tables is

    max(0, C + max(0,B−q) − L − T) ≤ J ≤ min(C, N−max(L,T)).

To see why, let i count cases succeeding on both singles. The union of their successes has size L+T−i. The baseline-loss cap requires i ≥ B−q. Fit C successes into the union first for the lower bound. Reversing priority gives the upper bound when the smaller single arm is nested in the larger. The Lean theorem also constructs a table for every intervening integer.

With q = N there is no restriction. Treating the rounded reports as illustrative exact marginals scaled to 1,000 common units, the sharp intervals are 0–44% and 0–46%. With a cap of 5% of all units, the second lower bound rises to 15%. If each unit satisfies B ≤ L ≤ C and B ≤ T ≤ C, the interval becomes

    max(0,C+B−L−T) ≤ J ≤ C−max(L,T).

That gives 0–8.9% and 20–26% respectively. Neither monotonicity nor this illustrative common population was established in the data. In particular, an aggregate +20-point interaction alone is compatible with zero joint-only successes. These are identification bounds conditional on marginals and assumptions, not confidence intervals. See ArmBounds.sharp, unrestricted, monotone_range, decompose and the four worked examples in EditCost/Foundations/ArmBounds.lean.

## Replay

Run `python3 analyze.py` here with assertions enabled. The 24 cells in `arms.csv` were transcribed from the above figures and table. The standard-library script rewrites `contrasts.csv`, `portfolio.csv` and `witnesses.csv`. The last file contains synthetic endpoint tables with response bits ordered B,L,T,C. It validates all interior integers before keeping the endpoints. A baseline loss counts once even when both singles fail.

An optional independent audit of all 24 values uses PyMuPDF. Download the exact [version 2 PDF](https://arxiv.org/pdf/2604.07789v2) and run `python3 check_source.py /path/to/paper.pdf`. It checks the document hash, axis spacing, vector bar heights, printed baselines and pair table values. No PDF is redistributed.
