# The Information Cost of Software Change

**Why can a one-line change take longer than writing a thousand lines from scratch?**

Imagine enabling a fast path with a single flag. Enabling it is correct only if every supported configuration still works. One reliable contract might settle the question. If the only available observation is a test on one configuration, any untested combination could still hide a regression.

This project studies how the cost of making a correct edit depends on **which decisions remain unresolved, how an editor can obtain the missing information, and what a failed attempt reveals**. We use Lean 4, exact finite calculations, simulations, executable software changes and published coding-agent traces.

[Research guide](RESEARCH.md) · [Open conjectures](CONJECTURES.md) · [Next experiments](FRONTIER.md) · [Verification record](verification/README.md)

## Start with one example

Suppose one of 100 files holds the active contract. Each file can contain one of 101 values. A read returns the value in that file. A submission guesses a file and value together. A failed submission names the active file. Both actions cost one.

| Allowed strategy | Optimal worst-case actions |
| --- | ---: |
| Complete all reading before the first submission | 102 |
| Allow reads after a failure | 3 |

Try a patch. If it fails, read the named file and submit its value. The failure tells the editor where to spend the next read. [Switch.lean](EditCost/Accessibility/Switch.lean) proves both optima for arbitrary file and value counts of at least two. This separation depends on the diagnostic. Real edits need not have that property.

Open [Decision-Lab.html](interactive/Decision-Lab.html) locally to change the read prices and feedback in a different example with overlapping sources and two validation jobs.

## Three rounds

| Report | Question | Evidence |
| --- | --- | --- |
| [I · The cost of a feature in a growing codebase](papers/The-Cost-of-a-Feature.pdf) | Which kinds of work can grow exponentially? | Read bounds, hidden behaviors, graph growth, staged migrations |
| [II · What a correct edit must rule out](papers/Edit-Cost-Research-II.pdf) | How many observations are enough to establish correctness? | Test certificates, a Python packaging case study, repository search and agent outcomes |
| [III · What to read and when to try](papers/Edit-Cost-Research-III.pdf) | When do access and feedback substitute for or amplify each other? | Adaptive policies, joint failure, real patch subsets, program variants and 2,000 public agent runs |

The [literature review](literature/Edit-Cost-Literature-Review.pdf) and [searchable reading list](literature/Edit-Cost-Reading-List.html) cover 50 sources. Download the HTML files or open them from a checkout. Both work offline.

**What remains open.** A bound on observations in a specified game does not establish a law for human hours or agent tokens. Repository size alone was a weak predictor in our held-out feature analysis. We have yet to measure how the same feature changes in cost as a system grows under controlled conditions.

## Reproduce from a checkout

Use CPython 3.12, Node.js and the [pinned Lean toolchain](lean-toolchain) with Lake available on PATH. The project uses the Lean standard library. On Linux or macOS, run these commands from the repository root.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 verify.py
```

Verification runs offline after installation. It builds the proofs, audits their axioms and rechecks the compiled declarations in a fresh Lean environment. It also checks the reports and datasets, tests the calculator and regenerates the analysis outputs from code and inputs alone.

Use `python3 verify.py --strict` to require byte equality for all 59 outputs. The default allows small floating-point differences and equivalent CSV formatting. The [verification guide](verification/README.md#reproduce-one-round) gives the commands for each round.

For a shorter run, choose one of these entry points.

```sh
lake build
python3 verify.py --only lean
python3 verify.py --only publications
python3 verify.py --only compatibility landscapes
python3 verify.py --only growth chain reliability
python3 experiments/compatibility/choose_suite.py 18 0
```

## Project map

| Directory | What you will find |
| --- | --- |
| [EditCost](EditCost) | 40 Lean modules grouped by subject. [Import all modules](EditCost.lean) or use the [theorem index](verification/theorems.tsv). |
| [experiments](experiments) | Six empirical studies, exact solvers, data extraction and instructions for optional source reconstruction |
| [simulations](simulations) | Three seeded experiments with exact reference calculations |
| [datasets](datasets) | Pinned manifests, numeric observations, proof witnesses and frozen results |
| [verification](verification) | Verification procedure, provenance and per-theorem dependencies |
| [papers](papers) · [literature](literature) · [interactive](interactive) | Research reports, reading materials and the decision calculator |

The public data consist of derived tables and manifests. Raw agent conversations and source caches stay outside the repository. Each study documents its upstream sources, selection rules and limitations.
