# CL-71 / P88: quantitative stationary reads and fixed reference

## Statement and scope

For N > 0 consecutive ticks of the actual mixed Response step, let D be the sum of the signed quadratic read differences for the two phase inputs. In a compatible real inner-product realization J with bounded read operator T, if the adjacent orbit matrix elements are bounded in magnitude by M, then without reference |D/N| ≤ 8|ab|M/N. For a fixed native reference r invariant under the same step, add 4|b|‖T J(r)‖/√N. The bounds hold uniformly in the chosen starting tick. The formal theorem admits M = ‖T‖, or M = 1/2 for a symmetric effect, in particular an orthogonal projection. It also proves that the reference matrix element vanishes if its read pairing with the orbit is preserved by simultaneous stepping. Claim a656bbf9432f423fa0588105eb57c749; claim base 9f6952c4021ec48c00f7130991b6462959a446e0. The comparison realization and read representation are explicit hypotheses, not new existence results.

## Reuse and dependencies

P88 and knowledge/reports/OPEN_PROBLEMS_REVIEW.md. Phase3_0186.GenesisDRPStationaryContrast supplies ff_drp_stationary_sum_boundary (exact native no-reference telescoping). Phase3_0186.GenesisDRPFixedReference supplies ff_drp_reference_actual_sum (the two actually evolved sources with the same invariant reference), ff_drp_reference_orbit_unit, ff_drp_reference_orbit_orthogonal, ff_drp_reference_sum_energy (native vector sum squared norm natR N), and ff_drp_reference_matched_contrast (different, age-dependent reference). The comparison bridge was searched for a pre-existing endpoint binding those native identities to the quantitative reads; the new endpoints do the explicit transport using Bridge.RealEvaluation.

## Derivation and countercheck

The exact native sum consists of two endpoint matrix elements with opposite signs and a reference term q(r, sum z). Bound the endpoints separately by M, and use Cauchy–Schwarz and the exact native norm √N for the orthogonal sum. For the effect bound, expand the quadratic reads of two orthogonal unit modes' sum and difference: their difference is four times the off-diagonal read, while each form value is in [0,2]. The commuting case reduces to constant overlap; its sum would grow as N times that overlap but cannot exceed a constant times √N. The independent Python control reconstructs the quadratic reads on rational comparison coordinates and checks the signed sum and squared remainder inequality. A bounded symmetric tridiagonal comparison read with alternating off-diagonal entries ±1/2 (norm at most 1 by the two weighted shifts' norm bounds) has zero signed mean on each even window starting at zero, but instantaneous absolute contrast exactly 4 when a=b=1. Hence no universal decay of the mean of absolute contrasts follows, even for one fixed bounded read; this example is not claimed to be a native cut. A moving or matched reference is outside the invariant finite-energy estimate; the native matched endpoint already exhibits the separate possibility of a constant matched contribution.

## Primary sources

J. von Neumann, “Proof of the Quasi-Ergodic Hypothesis” (1932), PNAS 18(1), 70–82, https://doi.org/10.1073/pnas.18.1.70. Original publisher PDF pp. 70–71 checked for the Hamiltonian-flow Hilbert realization, unitary group and spectral setup. That is context for comparing signed averages, not the proof used here. The present bound is a finite endpoint and orthogonal-sum calculation for specified CNNA packets; it neither assumes classical Hamiltonian flow nor invokes an ergodic theorem.

## Implementation and build evidence

StationaryRead.lean: stationary_average, actual_average, bounded_read, effect_read, projection_effect, fixed_constant_pair_zero and step_invariant_reference_zero. Isolated Mathlib-bridge comparison; no source or import graph changes. See build.log and axioms.log. Preliminary attempts exposed import-cache timing, native-vs-real notation ambiguity and unfolding issues. No full production build is asserted.

## Result and remaining obligations

Resolved as a conditional, isolated mathematical comparison candidate, pending independent review and integration. The norm on the reference is that of the represented action T J(r), not a converted count. No stochastic rate, no spectral gap and no vanishing of the mean unsigned instantaneous contrast. The existence of a faithful compatible ambient classical representation is the existing CL-23 direction, not a new blocking child for this conditional statement. No other new proof obligation was needed.

## Integration and paper placement

Register as a Mathlib-bridge comparison for P88 / Paper E; retain the native finite identities and the moving-reference countercase as separate anchors. Preserve the explicit representation and fixed-reference conditions on any eventual paper statement.
