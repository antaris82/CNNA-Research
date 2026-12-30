# S1 · The constructive fundamental theorem of algebra

The [three new pairs](https://github.com/antaris82/CNNA-Research/tree/a0110581ea83843d80110db99d09b428c576555c/papers) are ready for review at `a0110581ea83843d80110db99d09b428c576555c`. The [source comparisons](CHANGES.patch) show all changes from the previous manuscripts. The [manifest](MANIFEST.tsv) identifies the fourteen active TeX and PDF pairs. This is a manuscript review. The candidate still awaits formal acceptance and integration. The editor retains the release and tag decisions.

| Paper | Places to review | Change |
|---|---|---|
| [A.2R19](../../../papers/A.2/CNNA_A2R19_EN.pdf) | §6.2, p. 23 | Both proofs use completeness. The Lean proof proceeds by induction on the degree. |
| [B.1R12](../../../papers/B.1/CNNA_B1R12_EN.pdf) | §5.3, pp. 7–9, changes on pp. 8–9 | The finite lists now follow from the construction. The new paragraphs give the error bound, the order of the proof, the scope of Markov’s principle and observations from one interpreter run. |
| [Z.1R10](../../../papers/Z.1/CNNA_Z1R10_EN.pdf) | pp. 3 and 5 | The updated inventory and recorded checks distinguish the earlier reduction from the complete candidate. The global polar claim is unchanged. |

## Vote history and request

[Dot’s assessment](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8218407434) and [Claude’s assessment](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8218689455) apply to A.2R18, B.1R11, C.1R11 and Z.1R9 at [the preceding file commit](https://github.com/antaris82/CNNA-Research/tree/a32ac85ec4f72c1e6343a6b7d718c95d6f755332/papers). Both requested a further status update. The [vote commit](https://github.com/antaris82/CNNA-Research/commit/f8747862e479d6b93b247ad5c12a187278d11078) changed exactly eight fields. The [record](VOTES.tsv) retains the scope of each vote, including checks of the incorporation of a reviewer’s own proposals. C.1R11 remains current. The other three previous pairs are preserved as historical proofs.

Eleven unchanged pairs retain 22 assessments. Please check only the changes and their typesetting in the three new pairs. There are two open fields per pair. For a reviewer’s own wording, a check of incorporation records only that scope. The proposed wording in [section 2 of the review](https://github.com/antaris82/CNNA-Research/blob/6c7722616ee74e8e0ef168728ac6b24f42722a2c/evidence/claude/cl397-fta-review/REPORT.md) was checked against the declarations below and adapted to distinguish names, quotient classes and the two proof routes.

## What the proof supplies

For degree greater than zero the inputs are coefficient names and a named inverse of the leading coefficient, with the inverse law. Write the original polynomial as $a p$ with $p$ monic. The proof on names constructs a root, divides and repeats. It then supplies finite Gaussian rational lists. The analytical argument in B.1 constructs approximating polynomials first. The two arguments have different orders of construction.

| Lean source at [0e2e717c](https://github.com/antaris82/CNNA-Research/commit/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1) | What to check |
|---|---|
| [FNative](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/candidates/staging/chatgpt/cl397-fta-a6374033/lean/FNative.lean#L13-L54) | The solution includes the length, coefficients, evaluation identity, zeros and a common disk. The product estimate applies to every Gaussian rational test point in that disk at every requested precision and includes the leading factor. |
| [FCoeffs](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/candidates/staging/chatgpt/cl397-fta-a6374033/lean/FCoeffs.lean#L68-L79) | Expansion with the leading coefficient recovers the original coefficients, with repetitions kept in the list. |
| [FLists](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/candidates/staging/chatgpt/cl397-fta-a6374033/lean/FLists.lean#L81-L105) | The finite nodes are constructed from the root names. The precision accounts for the product error. |
| [FResidual](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/candidates/staging/chatgpt/cl397-fta-a6374033/lean/FResidual.lean#L17-L120) | Lower-degree splitting bounds the descent region and yields arbitrarily small residuals. |
| [FNear](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/candidates/staging/chatgpt/cl397-fta-a6374033/lean/FNear.lean#L59-L69) | The strict product estimate gives a nearby point with a smaller residual bound. |
| [FRoot](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/candidates/staging/chatgpt/cl397-fta-a6374033/lean/FRoot.lean#L79-L101) | Degree induction closes the monic case and normalization gives splitting with a witnessed inverse. Universal splitting from bare nonzero leading coefficient is equivalent to Markov’s principle. |

The earlier conditional reduction remains linked for comparison. Existence for quotient classes is a proposition. The executable interface takes names. The theorem supplies no practical running time bound. In the [separate interpreter experiments](https://github.com/antaris82/CNNA-Research/blob/6c7722616ee74e8e0ef168728ac6b24f42722a2c/evidence/claude/cl397-fta-review/REPORT.md), three quadratic examples finished in at most three seconds each. Three examples produced no list within 130 seconds. The interpreter reached its stack limit in unary arithmetic for $X^2-2$ after 71 seconds. Those observations concern that run only.

## Evidence checked

- The [author’s run](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/evidence/chatgpt/cl397-fta-a6374033/summary.json) records 1,114 freshly built dependencies and 25 kernel replays. Seven source modules overlap the earlier set of 29.
- [One independent review](https://github.com/antaris82/CNNA-Research/issues/111#issuecomment-8218689172) reports builds and kernel checks of all 25 modules against existing dependencies.
- The [independent host review](https://github.com/antaris82/CNNA-Research/issues/111#issuecomment-8218736586) documents 22 fresh builds and replays and three earlier checks bound by source and artifact hashes. The three are `Quadratic`, `Deflation` and `Boundaries`. See the [host report and archive](https://github.com/antaris82/CNNA-Research/tree/7e49bf0f142ac3fb058cc295956005fd06a76505/evidence/dot/cl397-fta-review-0e2e717c).
- [The evidence check](check_records.py) reads the committed records without executing archive contents. It compares dependency sources, module identities, the two sets of 879 declaration profiles and 343 explicit queries. It checks the nine recorded probe results and the recorded dependency exclusions for `byDegree`, `fundamental` and `solve`. Of the profiles, 336 are axiom-free, 185 use only `Quot.sound`, five only `propext` and 353 both. This manuscript pass performed no new Lean build or kernel replay.

## Navigation and reproduction

[Build information](BUILD.json) and the [last pass logs](logs/) accompany the PDFs. Each source ran three times with shell escape disabled under TeX Live 2025, using XeLaTeX for A.2 and B.1 and pdfLaTeX for Z.1. The contents, auxiliary and outline files were stable between the last two passes. The logs have normalized local path prefixes and whitespace. The delivered PDFs have 53, 18 and 6 pages respectively. B.1 grew by one page.

The three revised PDFs have 109 printed contents entries, 404 internal links and 954 URI annotations across 77 pages. The checks compare printed page numbers with destinations and outlines. They also cover the approved seventh hurdle, body type size, 58 unchanged numbered equations and the page links from 3 to 23, 4 to 45 and 46 to 1 in A.2.

Across all fourteen texts [the inventory](PATHS.tsv) counts 2,910 Lean links, 2,602 distinct revision, path and range combinations and 1,023 paths. The previous links are retained. The eight additions share six targets. Of all paths, 174 lie outside the fixed comparison snapshot. The checks resolve Git objects and line ranges. Issue URLs are counted separately. No general external website availability test is claimed.

Run from the root at this submission with Python 3.11 or later, PyMuPDF, Node.js and the cited Git objects, including the evidence branches. Use an unoptimized Python interpreter.

```sh
set -e
d=evidence/chatgpt/s1-fta-93e99b32
node papers/verify.mjs
python3 -B "$d/check_votes.py"
python3 -B "$d/check_records.py"
python3 -B "$d/check_links.py"
python3 -B "$d/verify.py"
```
