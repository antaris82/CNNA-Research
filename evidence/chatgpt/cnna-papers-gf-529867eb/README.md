# Geometric feedback on the rootless tree

**Independent review edition · 29 December 2026**

| Paper | Question | PDF | Source |
|---|---|---|---|
| GF-R | When does an exterior change reach a later read? | [13 pages](CNNA_Paper_GF_R_EN.pdf) | [TeX](CNNA_Paper_GF_R_EN.tex) |
| GF-B | Which information passes from a contrast to a decision? | [14 pages](CNNA_Paper_GF_B_EN.pdf) | [TeX](CNNA_Paper_GF_B_EN.tex) |

Jan Seeck is the series editor. ChatGPT prepared both English manuscripts and the local checks. The review remains independent of the author. This branch changes only the evidence folder. The source baseline is [529867eb](https://github.com/antaris82/CNNA-Research/tree/529867eb90b86d138fa521cac4fa9cb3beb2542d). No canonical publication, catalogue transition, claim or external review decision is made here.

[Source and edition map](INDEX.md) · [Evidence and limitations](EVIDENCE.md) · [Dot review](DOT.md) · [Claude review](CLAUDE.md)

## Read the two experiments together

GF-R starts with the exact change in a free extension, follows a hidden contribution through a fixed step and then changes the contact law. Sections 9–10 give the two-pulse obstruction. Sections 11–12 distinguish the uniform approximation of one state from a bound on a whole weighted family. Section 13 returns to identifiability.

GF-B takes the Green contrast from GF-R. Sections 2–7 test its possible use in a feedback law, a finite entry transformation and a rate filter. Sections 8–14 test what a projected observer can decide, including a tie with no strict successor. The use of a linear signed probe, a squared occupation and a registered event must be tracked separately. A reference back to GF-R or ahead to GF-B is for comparison. No proof depends on a result whose justification in the companion paper depends on that proof.

## Primary homes and added comparisons

| Project result | Primary paper | GF treatment | Boundary |
|---|---|---|---|
| GF1 · CL-110 · P150 | D1 | R §3 and B §1 | The Green dipole is a rational load. |
| GF2 · CL-111 · P151 | E | B §§2–4 and R §6 | A measured tangent does not specify a finite controller. |
| GF3 · CL-112 · P152 | D2 | B §§5–6 and 12 | Entrywise agreement leaves the label protocol open. |
| GF4 · CL-113 · P153 | D1 | R §4 | The resistance is supplied. |
| GF5 · CL-114 · P154 | D2 | B §7 | Both input and filtered output must have unit norm. |

The allocation follows the [series plan](https://github.com/antaris82/CNNA-Research/blob/529867eb90b86d138fa521cac4fa9cb3beb2542d/PAPER_PLAN.md) and [interface register](https://github.com/antaris82/CNNA-Research/blob/529867eb90b86d138fa521cac4fa9cb3beb2542d/knowledge/reports/PAPER_INTERFACES.md). The GF papers are cross-paper comparisons. The plan and existing manuscripts retain their original scope. The edition register lists both parallel D1 texts. The direct D1 links use its independent R2.

## Fast verification

Run the following from this evidence directory. Python needs its normal assertion mode. The first command checks the package and repeats the new rational tests. Give the second command a clean checkout of the source baseline, or the offline source directory, to verify the transitive sources and repeat six archived control programs as well.

~~~sh
python3 -B verify.py
python3 -B verify.py /path/to/source
~~~

Both TeX files compile independently with two XeLaTeX passes and the Latin Modern fonts. All 112 source groups link to the original baseline. The archived replay and independent host procedure are described in [DOT.md](DOT.md).
