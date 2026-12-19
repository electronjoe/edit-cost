# Read the contract or try the patch?

Open [Decision-Lab.html](Decision-Lab.html) locally. The calculator evaluates every subset of three sources for a four-choice compatibility problem. It uses the [nested validation model](../EditCost/Accessibility/BundleTree.lean).

1. Keep the default prices and compare the best plan, no reads and greedy reading. Two jobs run in parallel. Reading either job's document leaves the other job as the bottleneck.
2. Buy both documents. The worst case falls from 31 to 15 cost units even though either document alone raises cost to 38.
3. Try corrections and vary the one-time setup cost. Observe how the break-even point changes with the number of repeated tasks.

Run `node interactive/check-calculator.js` from the repository root to compare the calculator with an independent small-world solver. The checks exercise its decision logic. The output is a worst-case model cost with fixed action prices.
