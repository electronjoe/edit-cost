# Growth and cost simulations

From the repository root run `python3 verify.py --only growth chain reliability` to regenerate all three sets of tables in a temporary directory. Running a script directly updates its checked-in results. Growth and chain use the Python standard library. Reliability adds NumPy.

## I · Parent selection and the active set

[growth.py](growth.py) writes [seven tables](../datasets/growth). N includes the root. In the one-parent model, the parent is uniformly sampled and a relevant parent passes relevance with probability one half. With two parents the draws use replacement. The root and a uniformly selected target need separate accounting.

- exact.csv uses exact history counts through N = 256 in the one-parent model and rounds ratios for display. Quantiles use the smallest integer k with cumulative mass at least the stated fraction.
- distribution.csv has the underlying integer counts and mass, plus probability and test share, for selected one-parent sizes. Use a big integer reader for the counts.
- simulation.csv samples 100,000 full trajectories with direct parent and edge draws. Extremely rare graphs can dominate mean_tests. The half_cost_min_K column is the largest cutoff whose upper tail still accounts for at least half the work. The next two columns give its probability and cost fraction.
- two_parents.csv uses exact count recurrences for p in {1/4,1/2,3/4}. It reports root and uniform-target results side by side. Only p = 3/4 has the two-parent finite bounds in Lean.
- two_parents_simulation.csv uses explicit ancestor bitsets in 10,000 independent graphs at size 256 per probability, with a uniform random target per graph.
- interaction.csv checks the constructed pairwise suites through 128 flags. The suite gives an upper bound, not the smallest covering array in general.
- staging.csv is an independent breadth-first search of legal states through ten switch pairs.


The program computes costs from the formulas. It does not launch exponentially many tests. The space of hidden worlds, the output being requested and the feedback on rejection are part of each model.

## II · Longest unresolved run

[chain.py](chain.py) uses exact integer weights for the longest block distribution and independently generates 270,000 Monte Carlo histories. The last three columns of [chain_exact.csv](../datasets/chain/chain_exact.csv) give the largest threshold whose upper tail accounts for at least half of spending, its probability and its share of expected spending. The serial cost includes the final successful submission. See [chain_mc.csv](../datasets/chain/chain_mc.csv) for the sampled longest runs.

## III · Joint failure of two information sources

[reliability.py](reliability.py) uses exact rational expectations for the chain and exhaustive enumeration of edge and joint-failure masks through six sites. Availability is independent across sites except for the explicitly global-outage alternative. In [exact.csv](../datasets/reliability/exact.csv), joint_miss denotes a per-site probability in local models and a single global outage probability for global_one_percent. The seeded [simulations](../datasets/reliability/monte_carlo.csv) illustrate why ordinary Monte Carlo misses rare long runs. [priced.csv](../datasets/reliability/priced.csv) compares integer read prices and the cost of raising each price by one.
