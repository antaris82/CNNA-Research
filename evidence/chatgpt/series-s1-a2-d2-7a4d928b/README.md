# A.2R8 and D.2R9 for review

The [wording decision](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8194007836) covers one opening sentence and ten evidence labels. The editor retains the decision on S1 and its tag. The [manifest](MANIFEST.tsv) identifies the fourteen review pairs by SHA-256 and Git blob. The other twelve pairs are byte-identical to their registered files at [7a4d928b](https://github.com/antaris82/CNNA-Research/tree/7a4d928bd54019868e9489bca0948a2eaff31681/papers).

| Pair | Base | Lines in the new source | Pages for review |
|---|---|---|---|
| [A.2R8](../../../papers/A.2/CNNA_A2R8_EN.pdf) | [A.2R7](../a2r7-review-3c693eca/CNNA_A2R7_EN.tex) | [146](../../../papers/A.2/CNNA_A2R8_EN.tex#L146), revision 130 | 1 |
| [D.2R9](../../../papers/D.2/CNNA_D2R9_EN.pdf) | [D.2R8](../../../papers/D.2/CNNA_D2R8_EN.tex) | [133, 157, 178, 222, 268, 280, 333, 403, 432, 511](../../../papers/D.2/CNNA_D2R9_EN.tex#L133-L511), revision 86 | 2–8, 10, 11, 13 and the revision on 1 |

A.2 now reads “Then someone asked about that rule.” The rest of the opening and the foil on page 44 are unchanged. D.2 uses Native in eight headings and Mathlib in Propositions 2 and 4, as defined in the legend. The mathematical statements, proofs, formulas and source targets remain unchanged. The word “inputs” now divides across lines on page 2 of D.2.

[Exact replacements](CHANGES.tsv) · [A.2 patch](A2R7_TO_A2R8.patch) · [D.2 patch](D2R8_TO_D2R9.patch) · [Prior pairs and typesetting passes](BASES.tsv) · [Check output](CHECK.txt)

## Checks

Both new PDFs were typeset with the repository's [typesetting script](../../../papers/review/typeset.mjs) using three XeLaTeX passes. See the [A.2 log](CNNA_A2R8_EN.log) and [D.2 log](CNNA_D2R9_EN.log). Visual inspection covered both title pages and the ten changed headings. The page-by-page editorial reading of the complete series is a separate step.

Run `python3 evidence/chatgpt/series-s1-a2-d2-7a4d928b/verify.py` from a checkout with the cited commits, PyMuPDF and GNU patch. The check compares both patches byte for byte, PDF text, 96 dpi page renders and link targets by page. On D.2 page 2 it allows the one word division and whitespace around inline mathematics. Across all fourteen pairs it checks hashes, revision labels, page counts, remaining initials in headings and Lean links. PDF annotations may split a reference across lines. The 2,839 count refers to TeX occurrences.

For each changed D.2 heading the check matches the following source line to the [range index](../series-s1-terminology-3c693eca/ANCHORS.tsv) and checks the 46 range digests in 26 source files. This run used the optional directory argument for a local copy of the exact Git blobs fetched at those pins. No Lean source changed and no new Lean build or kernel replay was performed.

## Prior votes

[Dot on the five corrections](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8193946069) · [Dot on A.2R7](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8193955218) · [Claude on both requests](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8193956711) · [Dot on the two new changes](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8194042751)

C.1R7, E.2R7, F.1R7 and H.1R7 passed the corrections review. D.2R8 passed the earlier edits but needed the heading changes. Dot passed A.2R7. Claude's vote on A.2R7 covered integration, typesetting and the shortened opening, excluding independent assessment of his own contributions. Each vote remains attached to its original files. The new pairs require their own checks of the edited lines and typesetting.
