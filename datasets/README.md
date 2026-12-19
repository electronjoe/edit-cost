# Data and provenance

[The manifest](../verification/datasets.tsv) lists every CSV, JSON and compressed network file by role, path and SHA-256. An input is required by the offline analysis. An output must be regenerated without first copying the saved answer. Some inputs, including workspace interventions and failure matrices, come from a separate upstream reconstruction step.

- [Repair panel](repositories/data) and [feature panel](repositories/features) have separate dictionaries. The historical panel label `data` refers to SWE-bench. The other label is `features`.
- [Compatibility](compatibility) contains two finite packing witnesses, schedules and measured response rows. [The guide](../experiments/compatibility) explains zero-based probe IDs and release rows.
- [Growth](growth), [chain](chain) and [reliability](reliability) use synthetic data with fixed seeds and exact finite checks. Read large integer counts as integers or strings.
- [Feature subsets](landscapes), [behavior variants](repairs), [trajectories](traces) and [oracle arms](oracle) have different observation units. See the [study index](../experiments) before combining any results.

The raw source trees, generated workspaces, private caches and upstream agent conversations are excluded. Rebuilding from upstream can require network access, additional tools and substantial storage. A fresh isolated checkout avoids accidentally replacing the reference observations. The archived CSV line endings are part of the recorded digests.
