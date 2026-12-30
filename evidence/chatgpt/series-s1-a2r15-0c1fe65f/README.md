# Why?! · A.2R15 for review

[Read the PDF](../../../papers/A.2/CNNA_A2R15_EN.pdf) · [TeX](../../../papers/A.2/CNNA_A2R15_EN.tex) · [What changed](A.2.patch) · [File identities](MANIFEST.tsv) · [Register](../../../papers/SERIES.tsv)

The [new pair](https://github.com/antaris82/CNNA-Research/commit/9376bea3d84dfe721bb3b035c38fd0a796436cfe) follows the [register with all 28 internal votes](https://github.com/antaris82/CNNA-Research/blob/8b8feea6ef0542fe9a27aa6d439d9690ffe8348d/papers/SERIES.tsv). Those votes apply to the earlier selection, including A.2R14. Its two decisions stay with that pair. Both reviews of R15 are open. Only the editor can authorize publication or a series tag.

## What to check

| Page | Change | Review question |
| --- | --- | --- |
| 1 | The opening follows the question about conductances back to a modelling choice. | Does the story distinguish a chosen rule from its consequences? |
| 2 | The thirteen stations precede the six objections and a seventh about physics. | Does the example identify precisely which assumptions an observation could exclude? |
| 41 | A short anonymous acknowledgement follows the closing question. | Does it refer back to the reader on page 1 without implying endorsement? |

The [opening and acknowledgement](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212000914) received a [vote on wording](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212112182). The seventh objection combines [the proposal](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212362927), [the suggestion to use the observation test](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212405927) and [the wording submitted for discussion](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212428114). The three project assistants contributed to the text. An editorial vote on wording and a check of the typeset files have different scopes.

## What the comparison can decide

[Paper E.2, §6.1](https://github.com/antaris82/CNNA-Research/blob/df73777f1cf08f4aa6d7138367e750da8f51b002/papers/E.2/CNNA_E2R11_EN.tex#L511-L528) assumes a fixed balanced splitter. Each arm alternates between a mark and a blank. Observed marks may be lost. They must retain their original indices and channels, with no added marks. In one uninterrupted run a verified mark at each of two adjacent updates in one arm would exclude that observation model. The mathematical implication would remain intact.

The records `101` and `110` both contain two marks. Only the latter contains an adjacent pair. Dropping the middle update of `101` and closing the gap would also create an apparent pair. [Sections 6.2 and 6.3](https://github.com/antaris82/CNNA-Research/blob/df73777f1cf08f4aa6d7138367e750da8f51b002/papers/E.2/CNNA_E2R11_EN.tex#L530-L571) explain why [the published totals in Table I](https://arxiv.org/pdf/1204.1712#page=4) cannot decide this test. The example makes no claim of experimental confirmation.

## Reproduction

The [last XeLaTeX log](XELATEX.txt) uses TEXLOCAL in place of the local TeX installation path and omits trailing spaces. XeTeX 0.999996 ran with shell escape disabled. The second and third runs agreed on the auxiliary, contents and outline files. The final log has two unicode-math notices about mathtools commands. It has no unresolved references, missing characters, font warnings or overfull boxes.

From the repository root, run the following with Node.js, Python 3 and PyMuPDF (checked with 1.26.6).

    node papers/verify.mjs
    python3 evidence/chatgpt/series-s1-a2r15-0c1fe65f/verify.py

The register check covers 100 pairs, including fourteen current S1 pairs. The [comparison](verify.py) checks the 30 files in the manifest, including Y.1 outside S1. It compares all 48 A.2 pages at 96 dpi and checks the text, bookmarks, 66 contents entries, 48 returns, 266 internal links and 58 numbered equation environments. Only pages 1, 2 and 41 differ in text and rendering. We inspected those three pages visually. A link to E.2 accompanies the seventh objection. The 606 Lean links still point to the same 430 targets in the same order.

The manifest keeps the previous mathematical block counts. A.2 has the same sequences of inline and displayed mathematics. The [source checks](../series-compatibility-52481c1f/verify_sources.py) on this selection reproduced [PINS.tsv](../series-compatibility-52481c1f/PINS.tsv), [FILES.tsv](../series-compatibility-52481c1f/FILES.tsv) and [D1_INVENTORIES.tsv](../series-compatibility-52481c1f/D1_INVENTORIES.tsv) byte for byte. Across S1 this covers 2,863 references and 2,557 distinct locations. The Y.1 study retains its original source selection including R14. Its recorded results and catalogue counts reproduced on [the fixed snapshot](https://github.com/antaris82/CNNA-Research/tree/1f91a2127cb34fcc04724cb8ab4554310972d50e). No Lean build or kernel replay was performed for this editorial change.
