# Why?! · A.2R16 for review

[PDF](../../../papers/A.2/CNNA_A2R16_EN.pdf) · [TeX](../../../papers/A.2/CNNA_A2R16_EN.tex) · [Changes from R15](A.2.patch) · [File identities](MANIFEST.tsv) · [Series register](../../../papers/SERIES.tsv)

The [editor approved](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212618119) the complete [seventh objection and closing line](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212581812), including the question about unobserved quantities. [Dot’s assessment](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212640179) covers this wording. Claude contributed to the paragraph and will check the insertion and typography. Both checks of the [new TeX and PDF](https://github.com/antaris82/CNNA-Research/commit/1cf10e3bb2bea9f444b812ca15e0f2b01c0b25ce) were open at submission. The thirteen other papers retain their 26 internal votes. Only the editor can authorize publication and the S1 tag.

## What to inspect

| R15 page | R16 page | Check |
| --- | --- | --- |
| 1 | 1 | The opening still asks who determined the conductances. Only the revision number changed. |
| 2 | 2–3 | “Why ask?” uses the body type size. The first three objections follow the table. The other four and the closing line fit on page 3. |
| 3 | 4 | The last line leads to the continuation of the table on page 41. |
| 4–5 | 5–6 | The two pages each list 33 entries. Extra space separates the clickable rows. |
| 6–40 | 7–41 | The link from page 3 to §6.4 lands on page 22, where equation (6.8) gives the two results. |
| 41 | 42 | “page 1” in the acknowledgement links to the opening. The person remains unnamed. |
| 42–48 | 43–49 | All appendix pages move forward by one. |

## What the three examples establish

- [A.2, §6.4](https://github.com/antaris82/CNNA-Research/blob/1cf10e3bb2bea9f444b812ca15e0f2b01c0b25ce/papers/A.2/CNNA_A2R16_EN.tex#L1251-L1284) compares two steps on the same path mode. Without an intermediate projection the coefficient is 1/8. Inserting the projection gives 9/16. This is a calculation about the evolution in the model.
- [Y.1, page 1](https://github.com/antaris82/CNNA-Research/blob/9f891f55d2f0d082095ab0cebfd40037eb08a0f5/papers/Y.1/CNNA_Y1R4_EN.tex#L109-L137) compares a star with three unit conductances and a triangle with conductance 1/3 on each edge. Every choice of terminal potentials gives the same terminal currents in both networks. “Never be observed directly” refers to the specified readout. An interior measurement would change the experiment. No theorem about all possible experiments follows.
- [E.2, §6.1](https://github.com/antaris82/CNNA-Research/blob/df73777f1cf08f4aa6d7138367e750da8f51b002/papers/E.2/CNNA_E2R11_EN.tex#L511-L528) assumes a fixed balanced splitter. Losses may delete marks. Channels and original update indices must be preserved and no marks added. Two verified marks in one arm on consecutive original updates of an uninterrupted run would contradict that observation model. [Sections 6.2–6.3](https://github.com/antaris82/CNNA-Research/blob/df73777f1cf08f4aa6d7138367e750da8f51b002/papers/E.2/CNNA_E2R11_EN.tex#L530-L571) explain why published totals cannot decide whether this happened.

## Verification

Run the following from the repository root with Node.js, Python 3 and PyMuPDF (tested with 1.26.6).

    node papers/verify.mjs
    python3 evidence/chatgpt/series-s1-a2r16-d660d0d3/verify.py

[The check](verify.py) compares both A.2 revisions and verifies the 30 files in the manifest, including Y.1 outside S1. The register contains 101 pairs and selects fourteen for review. The normalized PDF text of the final objection and its closing line agrees with the approved text. Removing Markdown delimiters and joining line breaks with spaces leave the words and punctuation intact.

The printed page numbers, their targets and the PDF outline agree on all 66 contents entries. Each of the 49 footers returns to page 5. All 269 internal links resolve. The 266 old targets follow the shift by one from former page 3 onward. The three additions are the return from the new page, the reference to §6.4 and the link to page 1. The additional external link leads to Y.1R4.

At 96 dpi the area above the footer on pages 4–49 matches the corresponding R15 pages except on pages 4, 5, 6 and 42. We visually checked pages 1–6, 41 and 42. In the [final XeLaTeX log](XELATEX.txt) the local installation path is abbreviated to TEXLOCAL and trailing whitespace is removed. Three runs with shell escape disabled gave stable auxiliary, contents and outline files on the last two passes. The two unicode-math notices concern mathtools commands. There were no missing characters, unresolved references, overfull or underfull boxes.

All 58 numbered equations and the 606 Lean links to 430 targets retain their order and content. The manifest carries forward the R15 mathematical block count plus the two inline fractions on page 3. The [source checks](../series-compatibility-52481c1f/verify_sources.py) reproduced [PINS.tsv](../series-compatibility-52481c1f/PINS.tsv), [FILES.tsv](../series-compatibility-52481c1f/FILES.tsv) and [D1_INVENTORIES.tsv](../series-compatibility-52481c1f/D1_INVENTORIES.tsv) byte for byte. These checks cover 2,863 references to 2,557 distinct locations across S1 at their cited revisions. No Lean build or kernel replay was run for this editorial change.
