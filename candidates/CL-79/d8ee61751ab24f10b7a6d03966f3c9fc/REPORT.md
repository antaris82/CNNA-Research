# CL-79 — Carrier comparison with positivity only on the added support

## Statement and scope

Claim `d8ee61751ab24f10b7a6d03966f3c9fc`; base Git commit `2820a97458e1dc4817921aca5a0a39ccf092c767`; source baseline digest `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`. Native Lean 4.35.0. For every type with decidable equality, duplicate-free lists L and M and f into TreeR QStar, assume f(x)=0 on L outside M, and f(x)≥0 on M outside L. Then the sum over L is ≤ the sum over M. No sign premise is needed on the intersection. No claim about infinite sums or a comparison carrier.

## Reuse and dependencies

CL-79 / audit F200. The only import is `Foundation.RealListSums`. Its source is `Foundation/Shared/Foundation/RealListSums.lean`, SHA-256 `36e7d9cbe6fb0968ebe24c80357c7ad7975a8a4b4c97e278b839c9b32cc25820`. In `LocalStar.SComplex`, the existing `sumRL_le_carrier` assumes nonnegativity on every member of M (lines 153–168); `sumRL_sub_carrier` requires inclusion, and `sumRL_le_of_subset` has the stronger sign premise. Exact-name, carrier-comparison and premise-pattern searches in the Lean sources found no endpoint with this weaker sign domain. Reuses `sumRL_congr`, `sumRL_pt`, `sumRL_swap`, `sumRL_le`, point-indicator symmetry and `memB_false_iff`. The finite sifting proof is the existing strategy with only the final sign argument narrowed; no second summation infrastructure.

## Derivation and countercheck

Sift the left-hand sum over M: a term from L contributes exactly f(x) if its index is in M, and zero otherwise by the zero-extension premise. Exchange the sums. The contribution at y in M is then f(y) if y lies in L, and 0 otherwise. In the first case the inequality is reflexive regardless of f(y); only the second case needs positivity. A negative common term is permitted: on L=[x], M=[x,y], f(x)=−2 and f(y)=1, the inequality is −2≤−1. The sign hypothesis on the added support cannot be dropped: take L=[], M=[y], f(y)=−1. Nor can zero on L outside M be omitted: take L=[x], M=[], f(x)=1. These examples are analytical boundary checks, not additional Lean endpoints.

## Primary sources

Bertot, Gonthier, Ould Biha and Paşca (2008), *Canonical Big Operators*, TPHOLs, [DOI 10.1007/978-3-540-71067-7_11](https://doi.org/10.1007/978-3-540-71067-7_11). Checked [the authors' full text, §4.3, p. 8](https://www-sop.inria.fr/marelle/bigops/main.pdf#page=8), specifically `partition_big` and `exchange_big`. These give the established finite reindexing mechanism in a commutative monoid. The candidate uses the analogous native list sifting and ordered sum operations over TreeR QStar. The paper's finite reindexing results do not assert this particular CNNA API signature, and the weaker sign premise is not a claim of novel mathematics.

## Implementation and build evidence

`CarrierDifference.lean` exports `LocalStar.SComplex.sumRL_le_carrier_diff_nonneg`. Only the isolated claim directory is proposed here. Reconstructed the base checkout from the owner-provided import and authenticated GitHub blobs; the entire indexed Git tree matched the remote tree `963b8a31a96392838da6bee9be4b64839298fd9b` and the commit bytes matched the pinned base SHA. The reservation was published and confirmed at `e8e9d5439c9bbbb52a244bc4c5aad41932829ff4` before building. Running in this separate base workspace: `lake build +Foundation.RealListSums` (29 jobs, exit 0), `lake env lean candidates/CL-79/d8ee61751ab24f10b7a6d03966f3c9fc/CarrierDifference.lean` (exit 0; abbreviated path label in build.log), and `lake env lean <temporary copy with #print axioms>` (exit 0). Lean 4.35.0, Lake 5.0.0-src+eb6cafb. See build.log and axioms.log. Only propext and Quot.sound; no mathlib, new axiom, sorry, native_decide or classical choice. No overall lake build or integrated host replay.

## Result and remaining obligations

The exact weakened sign premise is proved and isolated kernel-checked. No further proof obligation is required for this isolated statement. The candidate still requires independent Claude review and a ChatGPT countercheck before integration; it is not a closed change.

## Integration and paper placement

After acceptance place the endpoint beside `sumRL_le_carrier` in `Foundation.RealListSums`, with no new registered module and no caller changes required. Add its source anchor, hypothesis comparison and integrated host evidence to the shared catalogue at the release. It is a small native finite-sum API result, best kept in the reproducibility inventory or supporting foundation appendix, not promoted as a paper's main mathematical claim.
