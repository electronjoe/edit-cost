# Verification record

The integration checks below were performed on 19 December 2026. The original three labs were unpacked and compared against the files used for integration. Common modules and datasets appear once. The [module map](modules.tsv) records the original round and current location of every Lean source module.

## Repeat the checks

From the repository root, install CPython 3.12, the two dependencies in [requirements.txt](../requirements.txt), Lean 4.19.0 with Lake and Node.js. The integration environment used Linux x86-64, CPython 3.12.16, NumPy 2.3.5, pandas 2.2.3 and Node 24.24.0.

```sh
python3 verify.py --strict
python3 verify.py --only lean
python3 verify.py --only publications
python3 verify.py --only calculator
python3 verify.py --only growth chain reliability
python3 verify.py --only compatibility repositories landscapes repairs traces oracle
```

The first command runs everything. The remaining commands are alternatives for a narrower check. Add `--verbose` for individual study outputs. Standard verification requires no external datasets after checkout. The optional upstream methods in each study can execute outside code or download large archives.

## Reproduce one round

Each row lists the work first introduced in that round. Run `python3 verify.py --only lean` once for the shared proof library. The commands below replay each round's simulations and empirical analyses. They check the hashes of all 88 data files before regenerating the selected outputs.

| Report | Inputs | Outputs | Command |
| --- | ---: | ---: | --- |
| [I · Growth](../papers/The-Cost-of-a-Feature.pdf) | 0 | 7 | `python3 verify.py --strict --only growth` |
| [II · Correctness](../papers/Edit-Cost-Research-II.pdf) | 21 | 27 | `python3 verify.py --strict --only chain compatibility repositories` |
| [III · Access and feedback](../papers/Edit-Cost-Research-III.pdf) | 8 | 25 | `python3 verify.py --strict --only reliability landscapes repairs oracle traces calculator` |

The [publication manifest](publications.tsv) pins four PDFs and two offline HTML files by SHA-256. The publication check needs only Python's standard library. It checks the archived editions. Regenerating a PDF can change its metadata and hash.

## Lean

A fresh build succeeded with warnings treated as errors. [audit.py](../audit.py) checks module coverage, rejects selected placeholders, builds with Lake and asks Lean for the axioms of every public named theorem under the project's single-namespace convention. The [inventory](theorems.tsv) matches the original 581 names and their individual axiom sets. The only axioms used were `Classical.choice`, `Quot.sound` and `propext`. Counts include helper theorems.

| Round | Modules | Public theorem declarations |
| --- | ---: | ---: |
| I | 12 | 162 |
| II | 16 | 226 |
| III | 12 | 193 |
| Total | 40 | 581 |

[Replay.lean](Replay.lean) reads the compiled declarations and submits them to Lean's kernel again in a fresh environment with only `Init` and `Std` imported. It checks 3,504 unique declarations, including definitions, private proofs and generated lemmas. It verifies that all 581 listed names are theorems and checks each originating module. These two passes use the same Lean kernel.

Replay rejects project axioms and direct uses of `sorryAx` in the declarations it checks. Lean omits unsafe and partial code from kernel replay. The script permits those omissions only for internal names, such as compiler-generated execution helpers.

The two compatibility generators compare their emitted Lean text with [Measured](../EditCost/Information/Measured.lean) and [Calendar](../EditCost/Architecture/Calendar.lean). The palindrome checker compares all 69 read partitions and 100 proposal-target responses to the compressed Lean example and verifies the proof source digest. The Lean kernel proves the statements about those instances. Extracting and translating the data is an additional Python step.

When adding proof modules, update [EditCost.lean](../EditCost.lean) and [modules.tsv](modules.tsv). After reviewing changes run `python3 audit.py --write` and inspect the diff to [theorems.tsv](theorems.tsv).

## Offline replay

[verify.py](../verify.py) checked all 88 hashes in [datasets.tsv](datasets.tsv). Only 29 input files went into a temporary data directory. The nine studies regenerated all 59 expected output files byte for byte. The default mode also supports CSV parsing with small floating-point tolerances for different numerical libraries. Use strict mode to disallow that tolerance.

- The compatibility witnesses and rotation bounds passed. Independent integer programming with SciPy 1.17.0 recovered the same schedule frontiers.
- Independent solvers checked 624 feature game costs and both optimization objectives in 1,116 primary behavioral reconstruction games.
- The failure reporting tests covered all 128 pattern families on three IDs. The guarded decoder recovered all 1,460 held-out reports across overlapping splits.
- The interactive calculator matched 112 independently solved cases and seven fixed tests.

## Comparison with the original labs

The three original archives share files. The counts below include shared files in each archive. The integrated tree stores each once.

| Original archive | Proof modules | Data files | New data files |
| --- | ---: | ---: | ---: |
| `Edit-Cost-Lean.zip` | 12 | 7 | 7 |
| `Edit-Cost-Lab-II.zip` | 28 | 55 | 48 |
| `Edit-Cost-Lab-III.zip` | 40 | 44 | 33 |

All 88 data files matched the archives byte for byte. All 40 proof modules matched after updating import paths and the file references in three comments. The round II and III PDFs matched the copies in the lab archives byte for byte. The separate copies of those reports had different metadata. Their text, page images at 96 dpi, outlines and links matched the archived editions.

## Additional source checks performed during integration

| Inputs | Comparison against the archived observations |
| --- | --- |
| [Packaging](../experiments/compatibility) | Re-executed all 241 variants and 11 releases. Probe metadata, edit metadata, the matrix and release outcomes matched. |
| [Repositories](../experiments/repositories) | Regenerated all six repair and feature task/trial tables from pinned inputs. Parsed 233 source trees covering 60,775 modules. Both graph tables, 244,907 undirected edges and 31,296 workspace comparisons matched. |
| [Feature subsets](../experiments/landscapes) | Re-executed 408 variants. Eight timeouts were confined to aiogram 1670 as before. Excluded the entire task, leaving 376 variants across 16 tasks. All 82 endpoint repeats agreed. Observations and summaries matched. |
| [Behavior reconstruction](../experiments/repairs) | Re-executed the 31-program QuixBugs panel and generated 2,941 variants. The response matrix matched. |
| [Agent traces](../experiments/traces) | Re-extracted 2,000 public trajectories from pinned inputs. All recorded hashes and derived run rows matched. These were existing agent runs. |
| [Oracle interventions](../experiments/oracle) | Checked the 24 transcribed cells against the archived ORACLE-SWE v2 paper. |

The reconstruction used previously downloaded, digest-checked inputs where available. It did not commission new agent runs or repeat the upstream authors' benchmark evaluations. Timing, operating system and third-party packaging can affect source reconstruction. See each study's README for the scope of its claims.
