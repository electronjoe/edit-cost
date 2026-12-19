# Research reports

Read [round I](The-Cost-of-a-Feature.pdf) for the original cost distinctions, [round II](Edit-Cost-Research-II.pdf) for observation certificates and the first empirical studies, and [round III](Edit-Cost-Research-III.pdf) for joint access and feedback. The [literature review](../literature/Edit-Cost-Literature-Review.pdf) is a companion to round I.

The reports retain their historical filenames and refer to the original lab directories. Use this map for the integrated repository.

| Earlier reference | Current location |
| --- | --- |
| EditCost, Round2 or Round3 proof file | Search for its basename in the [module map](../verification/modules.tsv). The theorem namespaces are unchanged. |
| experiment.py, data | [Growth simulation](../simulations/growth.py) and [tables](../datasets/growth) |
| study/compat, schedules and choose_suite.py | [Compatibility](../experiments/compatibility) |
| study/scripts, study/data, study/features and study/results | [Repository analyses](../experiments/repositories) and [tables](../datasets/repositories) |
| study/scripts/chain.py | [Chain simulation](../simulations/chain.py) |
| third/reliability | [Reliability simulation](../simulations/reliability.py) |
| third/landscapes, third/repairs, third/traces, third/oracle | Corresponding directories in [experiments](../experiments) and [datasets](../datasets) |
| run.py or recheck.sh | Run `python3 verify.py` from the repository root. |

## Rendering the reports

The available PDF generation sources for rounds II and III are in [src](src). These are archival scripts with written narrative and some plotted data from the frozen tables. The round I and literature documents were available as final PDFs. The HTML reading list is self-contained.

To render in a separate directory, install the optional dependencies and set `EDIT_COST_FONTS` to a directory containing these TrueType files. Fonts are not bundled.

- `IBMPlexSans_400Regular.ttf`
- `IBMPlexSans_700Bold.ttf`
- `IBMPlexSans_400Regular_Italic.ttf`
- `NotoSerif-Bold.ttf`
- `DejaVuSans.ttf`

```sh
python3 -m pip install -r papers/src/requirements.txt
export EDIT_COST_FONTS=/path/to/fonts
src=$PWD/papers/src
out=$(mktemp -d)
(cd "$out" && python3 "$src/round2.py" && python3 "$src/round3.py")
```

The integration check compared the text, outline and rendered pages of both regenerated reports with the original 15- and 17-page documents. PDF timestamps may change even when the pages match.
