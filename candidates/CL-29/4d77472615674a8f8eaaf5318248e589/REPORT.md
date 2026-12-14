# CL-29 / P05 — exact liminf and limsup of the diagonal Haar count

## Statement and scope

Claim base 14f8b5850aa4858a11fb7e195423cc2647392ef2, published reservation 78acc9910b5f33a0a66f433a9414c705958c0be2. Pinned Lean 4.35.0, isolated classical comparison. For native b with positive unary count, put q = count(b) + 1 >= 2. At level n the actual native Haar rate evaluates to lambda_n = (q-1)q^n and has integer multiplicity (q-1)q^n. The comparison count N(x) is the cumulative multiplicity of levels with lambda_n <= x, plus the single zero mode if x >= 0. For every real threshold in [lambda_n,lambda_(n+1)) it equals q^(n+1). At real x tending to +infinity, liminf N(x)/x = 1/(q-1) and limsup N(x)/x = q/(q-1). There is no constant coefficient for this normalization. In fact N(qx)/(qx) = N(x)/x for x >= lambda_0.

This is a count for the specified diagonal realization, not a spectral identification for a different operator, a global geometric Weyl law, or a physical dimension.

## Reuse and dependencies

- Rootless_Global.G444HaarBoundarySpectralEnergy, LocalStar.Rootless.omegaHaarEnergyRate; Rootless_Global.G264SectorShellAccounting, LocalStar.Rootless.omegaWordLevelCount; both evaluated through the existing Bridge.NumberEvaluation (count, path, rationalValue and its arithmetic lemmas).
- Rootless_Global.G690HaarSpectralCounting, LocalStar.Rootless.r181Arity_difference, r181HaarMultiplicity_rate and r181HaarCumulativeCount. The sum binding uses the actual cumulative definition.
- Rootless_Global.G698HaarCriticalCounting, LocalStar.Rootless.r182CountingTotal and r182CountingTotal_closed. The native r182Counting_interval is already present for QStar thresholds; the candidate derives real endpoints and a real limit, with no transfer claim from rational density by itself.
- The scalar cast induction is the same proof pattern as the isolated CL-87 scalar candidate, not an import of an unintegrated file. P84/CL-84 concerns actual basis/domain identification and compact inverse on its own scoped carrier; this candidate does not assume or duplicate that result.

## Derivation and countercheck

Strict increase and divergence of the evaluated rates give a least excluded level by Nat.find. included_iff proves exactly that its preceding levels meet the <= threshold convention. counting_multiplicities replays the native cumulative recurrence. counting_card_included_modes identifies the count at nonnegative thresholds with the cardinal of the finite disjoint union of the level slots and one zero slot, not just a stipulated step function. The native closed formula gives the half-open chamber count. Dividing by the endpoints gives the lower strict bound and upper closed bound. Exact scaling follows by shifting one chamber.

At x=lambda_n the upper bound is attained. The samples x=lambda_(n+1)-1/2 stay inside their chambers even at q=2 and tend to infinity; evaluating the ratio there gives 1/((q-1) - (1/2)/q^(n+1)), which tends to the lower bound. Global eventual bounds and these two subsequential cluster points identify the real filter liminf and limsup. The interval ends on the right before the jump; sampling at the next eigenvalue would instead reproduce the upper bound. The formalized count includes the zero mode; deleting it changes the ratio by 1/x for positive x and does not change the asymptotics. The exact rational script independently checks chamber counts, endpoints, scale invariance and the right-sample error formula over q=2..32 and n=0..23.

## Primary sources

Alexander Bendikov, Wojciech Cygan and Wolfgang Woess, “Oscillating heat kernels on ultrametric spaces”, Journal of Spectral Theory 9 (2019), 195–226, [DOI 10.4171/JST/245](https://doi.org/10.4171/JST/245), [authors' paper, Theorem 3.2 and Theorem 3.3](https://arxiv.org/pdf/1610.03292#page=13). Checked the nonconstant logarithmically periodic factor for the p-adic on-diagonal heat kernel and its separate asymptotic comparison. That concerns heat-kernel behavior for a hierarchical Laplacian; it does not identify this diagonal multiplicity or these constants. No literature novelty claim.

## Implementation and build evidence

DiagonalCounting.lean contains the source bindings, finite multiplicity/cardinality and interval theorems, bounds and scale invariance, and the liminf, limsup and nonconvergence endpoints. See build.log and the twelve endpoint probes in axioms.log. The isolated pinned Mathlib bridge replay and targeted dependencies pass; no warning or error in the candidate and only propext, Classical.choice and Quot.sound. exact_control.py and exact_control.log record the independent rational comparison. This was not a full build, integrated replay or paper release.

## Result and remaining obligations

The stated classical P05 comparison is covered, pending independent review. No new required child obligation was found. A different carrier's spectral or geometric interpretation is outside this claim.

## Integration and paper placement

Register as a separate classical comparison file under the pinned Mathlib bridge with P05 bindings and Paper D1 placement. Keep the native G690/G698 results distinct from the classical realization and obtain exact revision-matched independent checks before any integration or release.
