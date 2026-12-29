# S1 · Independent manuscript review

The [register](../../../papers/SERIES.tsv) and [file manifest](MANIFEST.tsv) distinguish two requests. Please give separate decisions for the exact PDF and TeX digests of each changed pair. A.1R5 and C.1R7 are unchanged. The editor retains the release and tag decision.

## A.2

The registered comparison point on the review branch is [A.2R8](https://github.com/antaris82/CNNA-Research/blob/f9814842f85420c4453128892e3b792cb461c0a7/papers/A.2/CNNA_A2R8_EN.tex). R9 was a private editorial proposal. The R10 patch covers the entire difference from R8. On p. 19 the corollary counts the first outlet step with at most half the energy left, for the initial store and empty input of D.2. On p. 38 the lower bound in E.2, IV.3, already has an analytical proof. The first question asks for its native formalization. Check the scope of the other five questions and the invitation that follows. No new weighted result is claimed in A.2.

| PDF | Source | Delta | Changed pages | Scope |
|---|---|---|---|---|
| [A.2R10](../../../papers/A.2/CNNA_A2R10_EN.pdf) | [TeX](../../../papers/A.2/CNNA_A2R10_EN.tex) | [R8 → R10](A2R10.patch) | 1,2,12,19,31,37,38 | Opening, meaning of the title, names for the real completion and switches, half-energy corollary, stations 6–13 and six questions followed by the invitation. |

## Eleven other papers

| PDF | Source | Delta | Changed pages | Scope |
|---|---|---|---|---|
| [B.1R7](../../../papers/B.1/CNNA_B1R7_EN.pdf) | [TeX](../../../papers/B.1/CNNA_B1R7_EN.tex) | [R6 → R7](B1R7.patch) | 1,5,13,14 | Choice principles, double rotation and the distinction between the F.1 moment and the register shares. |
| [D.1R9](../../../papers/D.1/CNNA_D1R9_EN.pdf) | [TeX](../../../papers/D.1/CNNA_D1R9_EN.tex) | [R8 → R9](D1R9.patch) | 1,23 | E.2, equation (2.1). |
| [D.2R10](../../../papers/D.2/CNNA_D2R10_EN.pdf) | [TeX](../../../papers/D.2/CNNA_D2R10_EN.tex) | [R9 → R10](D2R10.patch) | 1,14,26,29 | Five reflections and two preparations. Pair-LLPO is defined in B.1, §4.1. |
| [D.3R5](../../../papers/D.3/CNNA_D3R5_EN.pdf) | [TeX](../../../papers/D.3/CNNA_D3R5_EN.tex) | [R4 → R5](D3R5.patch) | 1,5 | Site and partner widths. Register construction from E.1, apparatus in E.2. |
| [D.4R5](../../../papers/D.4/CNNA_D4R5_EN.pdf) | [TeX](../../../papers/D.4/CNNA_D4R5_EN.tex) | [R4 → R5](D4R5.patch) | 1,2 | Site and partner widths. Signed test uses the E.1 registers. |
| [E.1R3](../../../papers/E.1/CNNA_E1R3_EN.pdf) | [TeX](../../../papers/E.1/CNNA_E1R3_EN.tex) | [R2 → R3](E1R3.patch) | 1,7,8 | Meaning of the partner index and the six measurement questions. |
| [E.2R8](../../../papers/E.2/CNNA_E2R8_EN.pdf) | [TeX](../../../papers/E.2/CNNA_E2R8_EN.tex) | [R7 → R8](E2R8.patch) | 1,16,27,43 | Analytical control for (2,6,1) and the three gate subscripts. |
| [F.1R8](../../../papers/F.1/CNNA_F1R8_EN.pdf) | [TeX](../../../papers/F.1/CNNA_F1R8_EN.tex) | [R7 → R8](F1R8.patch) | 1,2 | Binary feeder from D.1, §9.4. Explicit recurrence for the fourth reading. |
| [G.1R6](../../../papers/G.1/CNNA_G1R6_EN.pdf) | [TeX](../../../papers/G.1/CNNA_G1R6_EN.tex) | [R5 → R6](G1R6.patch) | 1,3,7 | Unit Haar contrasts and local width convention. |
| [H.1R8](../../../papers/H.1/CNNA_H1R8_EN.pdf) | [TeX](../../../papers/H.1/CNNA_H1R8_EN.tex) | [R7 → R8](H1R8.patch) | 1,6 | Double rotation in D.2, §§7–9. |
| [Z.1R3](../../../papers/Z.1/CNNA_Z1R3_EN.pdf) | [TeX](../../../papers/Z.1/CNNA_Z1R3_EN.tex) | [R2 → R3](Z1R3.patch) | 1 | The local width conventions in D.4, G.1 and A.1. |

For E.2, p. 16, use the actual turn with cosine −3/5 and sine 4/5. It sends (1,−1) to (1/5,7/5), giving doses 1/50 and 49/50 respectively. Its sine term for A has a plus sign. The original equation (3.3) uses a supplementary angle. Check both early contacts, both endpoint denominators and the floor argument. This is a paper proof for a specified preparation and counting rule. No detector dynamics follow from the count alone.

## Reproduction

Run `node papers/verify.mjs` and `python3 evidence/chatgpt/series-s1-a2r10-f9814842/check_examples.py` from the repository root. The latter checks exact half-energy thresholds for q from 2 through 200, 512 blocks for the rational step and the two finite trains in F.1. The checks are finite. The new prose and mathematical arguments require independent review.

[Source lines](AENDERUNGEN.tsv) · [Selected Lean definitions](QUELLEN.tsv) · [Typesetting](TYPESETTING.tsv) · [Review basis](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8195445929) · [Dot's four votes on wording](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8195742801)

The comparison renders all pages at 90 dpi and compares the SHA-256 of their samples with the previous PDFs. It includes version lines and reflow. All 303 pages remain present. The ordered sequence of 2,839 Lean URLs is unchanged in the TeX files. We checked their corresponding PDF targets. This comparison does not rerun Lean or reload all external links.
