# S1 review of the evidence labels

The [page review](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8196942299) identified two obsolete status codes after the first pass on the changed lines. The base is [6fe10407](https://github.com/antaris82/CNNA-Research/commit/6fe1040746f89b0ea7353bec7ab2f738ce60a270). The [manifest](MANIFEST.tsv) records hashes and pages with changed renderings at 90 dpi. The twelve other pairs retain their exact bytes.

| Revision | Pages changed | What to check |
| --- | --- | --- |
| [D.1R10](../../../papers/D.1/CNNA_D1R10_EN.pdf) · [TeX](../../../papers/D.1/CNNA_D1R10_EN.tex) · [Patch](CNNA_D1R10_EN.patch) | 1 | The first-page legend names all six evidence labels in the links. The forum attribution and bibliography are unchanged. |
| [D.4R6](../../../papers/D.4/CNNA_D4R6_EN.pdf) · [TeX](../../../papers/D.4/CNNA_D4R6_EN.tex) · [Patch](CNNA_D4R6_EN.patch) | 1,7,8,9,10,11,12 | Seven notices now say Candidate. The page break keeps section 11 with its opening paragraph. |

Both patches reproduce the new TeX bytes with fuzz disabled. Both manuscripts were typeset with XeLaTeX. The final logs show no overfull boxes, missing glyphs, broken references or pending rerun. The 147 and 65 Lean references respectively retain their order and targets. Every cited Lean URL has a matching PDF link. The fourteen papers total 303 pages. This correction does not change mathematical assertions or confer series approval.

The earlier votes are [Claude on the changed lines](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8196308175), [Dot on A.2R10](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8196624836) and [Dot on the other eleven](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8196637840). No earlier vote is applied to either newly typeset pair. The separate conductance investigation in [#110](https://github.com/antaris82/CNNA-Research/issues/110) is outside the manuscripts.

## Follow-up votes

[Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8197171865) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8197253483) independently passed the [exact pairs](https://github.com/antaris82/CNNA-Research/commit/c502ae5d8ab9e0665750a0d6ca18f1b75b2049bf) for the changed lines and page layout. The votes concern D.1R10 and D.4R6. The release decision remains with the editor.
