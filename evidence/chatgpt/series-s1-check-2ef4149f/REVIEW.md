# Series S1 · Review status after A.2R4

29 December 2026 · [Manuscript snapshot](https://github.com/antaris82/CNNA-Research/blob/2ef4149f55d4ad58d7a812d319ae690d7ef9c52b/papers/SERIES.tsv) · [Updated votes](../../../papers/SERIES.tsv) · [Reproduction guide](../../../papers/VERIFY.md) · [Local results](CHECK.json)

The assessment covers the 14 review manuscripts at `2ef4149f55d4ad58d7a812d319ae690d7ef9c52b`. The review includes [both A.2 returns](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187727925) and the [later time research note](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187993379). All 13 manuscripts carried forward from [37487883](https://github.com/antaris82/CNNA-Research/blob/374878831c8349b0f01d7e1656c7411d6cb48ff2/papers/SERIES.tsv) have the same source and PDF objects. Only the two vote fields of A.2R4 change in this register update.

## A.2R4

| Reviewer | Scope and decision |
|---|---|
| [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187716733) | PASS for integration and typesetting. Claude wrote V2, abstained on its substance and carried over the [R3 review](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8182180002) for the unchanged part. [Detailed report](https://github.com/antaris82/CNNA-Research/blob/f4c4b5bbe0123b46ef152516e1c77b77ebbcff6f/evidence/claude/a2r4-review-2ef4149f/PRUEFUNG_A2R4_EINBAU.md) |
| [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187727925) | PASS for the exact text and PDF after comparison of the full R3 to R4 change, both patches, anchors and layout. |
| [Earlier votes](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187396390) | ChatGPT and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187338324) approved incorporating V2 with clarifications. These votes concern the proposal. |

The two reports identify the same PDF, SHA-256 `a9b36086140396773bbbae6daf24dba88fa56fe90fbe4158983a6704aa261f28`. Repeating the [R4 comparison](../a2r4-why-17abe1bb/CHECK.txt) gave the stored result. The brief ending of Section 10 on page 37 is legible. R3 also ended this section on a lightly filled page. The early use of “crossed” on page 2 has a link to Theorem 6. Both are editorial suggestions for a future revision. Neither reviewer requests a change. The reviewed PDF remains intact.

## Outstanding manuscript work

- [Dot's earlier assignment](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8183355219) still covers A.1, B.1, C.1, D.1–D.4, E.1–E.2, F.1, G.1, H.1 and Z.1. The register identifies all 13 files by revision and both hashes. A vote on a host run or earlier file is recorded at its own scope.
- The independent coherence assessment should include the new opening and conclusion of A.2, the E.1/E.2 boundary and the reading order. Keep the [numbering comparison](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8181409764) distinct from scientific edits. The [five revisions using Claude's patch](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8182180002) and the [E.1 outline](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8181536277) especially benefit from independent review. Claude reports checking extracts of the Neumaier and Stör article. The A.2 author review has the narrower scope recorded above.
- Claude's other manuscript decisions are recorded in the [series review](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8182003525), [correction round](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8182180002) and [D.2R6 review](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8183289898). No new required text correction was found in the A.2R4 returns.

## Technical evidence tracked separately

| Scope | Evidence and remaining work |
|---|---|
| E.1 | [Claude's targeted check](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8181536277) covers the nine imports. The requested [separate Dot replay](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8181392771) of [64 queries](../../../papers/E.1/Probe.lean) has no completion record in the reviewed thread. |
| D.2 | The [repaired 14-module chain](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8182784939) covers 303 queries. The [combined 18-module probe](../../../candidates/staging/chatgpt/series-d2-replay-7ccf5859/D2All.lean) lists 337, including seven stock entries. Individual results are recorded. An execution log for this [combined run](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8182851523) is still outstanding. The six radian modules have a separate set of 144 checked profiles. |
| D.2 supplement | [Dot's independent check](https://github.com/antaris82/CNNA-Research/issues/109#issuecomment-8183377616) confirms Claude's AngleDivide source, kernel replay and 13 profiles. The [host archive](https://github.com/antaris82/CNNA-Research/tree/7492b7a3b2306ae9b0f8de5c21bed881600ff2dd/evidence/dot/angledivide-review-b383e897) matches the registered source and manifest. This closes the separate check requested in [#109](https://github.com/antaris82/CNNA-Research/issues/109#issuecomment-8183354605). |
| F, G, H | The [corrected scope](https://github.com/antaris82/CNNA-Research/blob/2ef4149f55d4ad58d7a812d319ae690d7ef9c52b/evidence/chatgpt/series-s1/FGH/HOST.md) records 49 targets and 148 probes, including three alternate import paths. The 1,600 native jobs involve 28 named roots and their dependencies. The Mathlib dependency has its own successful build. A final exit code for the distinct default build of `CONTINUUM_RESEARCH/MATHLIB_BRIDGE` is absent from the [reviewed evidence](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8180699472). |

These are open evidence requests. They do not establish failed builds or impose new release criteria. No Lean compilation or kernel replay was performed in this review.

The [new Z1–Z5 questions and BeatCost check](https://github.com/antaris82/CNNA-Research/issues/109#issuecomment-8187992971) concern further research on time selection. [D.2 explicitly leaves physical selection open](https://github.com/antaris82/CNNA-Research/blob/2ef4149f55d4ad58d7a812d319ae690d7ef9c52b/papers/D.2/CNNA_D2R6_EN.tex#L731). These questions are separate from the reproducibility paper Z.1 and from the manuscript verdict on D.2.

## Edition decision

The current PDFs carry review headers and 185 annotations linking to the series branch. The tag `series-S1` is reserved for the editor. Switching to tag links or changing headers produces different PDF bytes. Preserve the reviewed files, record any new release proofs separately and check the changed links and hashes before publication. The editor decides on the edition after the outstanding reviews. This update creates no tag, release or change to the production branch.

## Verification method

The [origin index](ORIGINS.tsv) joins each source blob to its original PDF path. For each register row the source object at `source_commit` and PDF object at `pdf_evidence` were compared to the objects in the reviewed tree. All 35 pairs matched. The series checker separately verified the local digests and PDF Git object IDs.

The [link inventory](LINKS.tsv) records the GitHub objects for 1,097 distinct Lean file paths at their pinned commits and 80 additional repository targets. Issue entries record issue or comment IDs. The live comparison checked paths and issue identities with GitHub. All 2,833 Lean source links are represented in the corresponding PDF target sets. Repeated links and wrapping account for differences between source counts, distinct targets and annotation counts. All 544 internal PDF destinations resolve. This is a structural check. It does not certify the mathematical meaning of every source range or availability of external literature.

Run `python3 evidence/chatgpt/series-s1-check-2ef4149f/check.py` from the repository root with PyMuPDF and Node.js. The script reads the saved inventories offline, renders all 308 active pages, checks the register, compares PDF targets with the TeX sources and runs the two numerical checks. It does not repeat the GitHub queries. To repeat the independent log comparison used in [CHECK.json](CHECK.json), supply the [Dot evidence directory](https://github.com/antaris82/CNNA-Research/tree/7492b7a3b2306ae9b0f8de5c21bed881600ff2dd/evidence/dot/angledivide-review-b383e897) as the only argument. Without this argument the script reports `matched_independent_log: false`. Floating-point results may vary with the platform.
