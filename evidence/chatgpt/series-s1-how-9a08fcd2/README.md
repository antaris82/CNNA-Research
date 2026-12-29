# Review of Y.1R2 and three S1 revisions

[File identities](MANIFEST.tsv) · [Series register](../../../papers/SERIES.tsv) · [Study](../../../papers/Y.1/Study/README.md) · [Contributor guide](../../../CONTRIBUTING.md)

The manifest uses paths relative to the papers directory. Each row gives the TeX and PDF digests and Git objects. The final row is outside S1. The source patches apply to the corresponding earlier TeX files. The documentation patches compare the root files.

## Review Y.1 separately

Read [How?!](../../../papers/Y.1/CNNA_Y1R2_EN.pdf) against [R1](../methodology-y1-r1/CNNA_Y1R1_EN.pdf) or use [the patch](Y.1.patch). The [pair](https://github.com/antaris82/CNNA-Research/tree/0a920f3543cddc41c24a5ef40c1cbf9a57d4584a/papers/Y.1) has 16 pages. Pages 1, 2, 3, 5, 7, 14, 15 and 16 changed in a page image comparison. The guide cites the original passages from the reviewed set. Its six-question link now includes the end of the A.2 box.

The eight commands in the two shaded examples on page 5 were extracted in both Poppler modes and executed against the rebuilt catalogue and pinned source tree. The new [test](../../../papers/Y.1/Study/check_examples.py) also checks the input records of the original implementation on two synthetic components with repeated references. The example uses two names from the same external component. Each appears once in the sorted list, and they have a common component fingerprint. See [the implementation](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/knowledge/review_identity.py#L23-L81).

The citation analysis now reads the three new sources alongside the eleven unchanged sources. The public control snapshots and four migrations reproduced the field selection. The catalogue was rebuilt from the tracked code tree with zero conflicts. The original catalogue results and the historical queue counts remain unchanged. The additional paper is excluded from citation counts.

## Review the S1 changes

The three [new pairs](https://github.com/antaris82/CNNA-Research/tree/389196106da0f1e5b5d5cac72337fbef081696ab/papers) need new decisions. A page comparison at 72 dpi with PyMuPDF 1.26.6 found the following changes.

| Revision | Pages | Requested check |
| --- | --- | --- |
| [A.2R12](A.2.patch) | 1, 41 | Revision label, link to the exact Y.1R2 PDF and a [fixed guide](https://github.com/antaris82/CNNA-Research/blob/763787aaf15424c57b6a80d3e56538598c99282c/CONTRIBUTING.md). The invitation and six questions retain the approved wording. |
| [B.1R9](B.1.patch) | 1, 8, 9 | Revision label, stable interval diagram and caption now together on page 8. Only the vertical plotting scale and grouping changed in the figure. |
| [Z.1R5](Z.1.patch) | 1, 3, 5 | Status table, exact Y.1R2 link, explanation of evidence and acknowledgement of the editor's role. Source inspection, replay, integration and physical identification remain distinct. |

The S1 set has 337 pages and 625 contents entries. Y.1 adds 16 pages and 36 entries. We checked each title and page destination, the footer return on every page and the internal link ranges. All 2,839 direct Lean links and the delimited mathematics in S1 match the previous order. The three revised PDFs have stable references after three runs, as does Y.1. No fresh Lean build was performed.

## Decisions and limits

[Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8199078221) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8199173317) passed the previously submitted S1 changes. The [intermediate register](https://github.com/antaris82/CNNA-Research/blob/763787aaf15424c57b6a80d3e56538598c99282c/papers/SERIES.tsv) contains all 28 decisions. Three superseded pairs retain their votes as historical entries. Eleven unchanged pairs retain both votes. [Dot's check of Y.1R1](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8199180485) approved the data reproduction only.

The [README correction](README.md.patch) and [proposed guide](CONTRIBUTING.md.patch) are submitted for review on this branch. There is no change to the licence, access rights, operational rules, main branch or release tag. The series release switch is still reserved for the editor. Its final PDFs and their links require verification after a release decision.
