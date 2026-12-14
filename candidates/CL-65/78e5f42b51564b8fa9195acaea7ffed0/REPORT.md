# CL-65 / P73: Resonance and inverse conditioning of the native action continuant

## Statement and scope

Let k and λ be rational, k ≠ 0, λ > 0, s = k²λ, A = (1−s)/(1+s), and θ = arccos A. At positive integer horizon N, fix an arbitrary native initial position x. The real evaluation of the native endpoint position is affine in the evaluation of the initial momentum, with slope B_N. The Lean index n represents N = n+1.

- The exact normalized gain is √λ |B_N| = |sin(Nθ)|.
- Some positive horizon has B_N = 0 iff s ∈ {3, 1, 1/3}; the converse exhibits horizons 3, 2, 3 respectively. At any horizon with zero slope the endpoint is constant in momentum.
- Otherwise each fixed-horizon endpoint map is injective on native momenta. For every integer H ≥ 1, some 1 ≤ N ≤ H has normalized gain at most π/(H+1). For every positive proposed uniform inverse constant C, even the fixed native inputs 0 and 1 violate the inverse Lipschitz bound at some horizon.
- The result is a classical comparison over the actual native modal iteration, not a classical import into the native core, an identification of the modal angle with an actual Ω Response angle, or a physical clock/measurement claim.

Claim base: 274421ce560a9d204a02a811eb98da0f6ef7cf4c. Validation checkout: 72fd11b4e394ce2292b7a46d54d798a41182eacf (claim event only). Lean 4.35.0.

## Reuse and dependencies

The native declarations are in the open LocalStar.Rootless namespace. Phase3_0092.WaveCore defines cnnaWaveMode (k rate x p : QStar) : QStar × QStar and supplies cnnaWaveCayley_unit. Phase3_0099.ActionContinuant defines cnnaActionContinuantPair (a : QStar) : TreeN → QStar × QStar with seed (0,1). Its cnnaMode_endpoint_coefficient (k rate p : QStar) (n : TreeN), assuming 1+k*k*rate ≠ 0, provides both zero-position endpoint formulas for n and n+1. Bridge.RealEvaluation supplies rationalInput : ℚ → QStar, rationalValue : QStar → ℝ and rational_injective. The candidate lifts the native pair directly, not a separately defined replacement recurrence. Phase3_0102.AngleContinuant shares the continuant in a distinct actual Response calculation; this candidate does not assume equality of parameters or dynamics. Catalogue/repository search for the full resonance and conditioning result found the analytic proposal in P73, not a pre-existing Lean discharge.

## Derivation and countercheck

The recurrence is D_(j+1) = 2A D_j − D_(j−1), D_(-1)=0, D_0=1. The sine addition law gives D_(N−1) sin θ = sin(Nθ) by induction on the native pair. Cayley unitarity A²+λ b²=1 and 0<θ<π give √λ |b|=sin θ; combine with B_N=b D_(N−1). If sin(Nθ)=0 then θ/π is rational, while cos θ is rational by construction. The Lean niven theorem restricts cos θ to −1, −1/2, 0, 1/2, 1; endpoints ±1 are excluded. Solving for s and exhibiting the corresponding angles proves the iff. Dirichlet approximation applied to θ/π gives 1≤N≤H and an integer j with |Nθ−jπ|≤π/(H+1). Sine is 1-Lipschitz and vanishes at jπ. Affine dependence follows by induction on the actual native iteration; comparison injectivity transfers back by rational_injective. The unit momentum pair witnesses the absence of a uniform inverse bound without assuming that near-zero nonzero rational coefficients can be numerically resolved.

The exact Fraction control checks 63,280 recurrence values over 791 distinct positive rationals p/q with p,q in 1..36 and N in 1..80; it found only the 92 predicted zeros. That stronger finite periodic-pattern check is not an all-horizon Lean claim. The excluded boundaries k=0 and λ=0 are not covered by the normalized argument (for k=0 the endpoint slope is identically zero; for λ=0 normalization is degenerate).

## Primary sources

- Ivan Niven, Irrational Numbers (1956), doi:10.5948/9781614440116. Publisher contents checked; original theorem page not available in the consulted view. The classical cosine restriction was cross-checked against the theorem formalizations, including A. Korniłowicz and A. Naumowicz, “Niven’s Theorem,” Formalized Mathematics 24 (2016), 301–308, doi:10.1515/forma-2016-0026 (formal consequences at the end), and the actual imported Mathlib.NumberTheory.Niven module (root declaration niven). This restricts rational trigonometric values, not the CNNA endpoint itself.
- The finite approximation used is the exact imported Mathlib declaration Real.exists_nat_abs_mul_sub_round_le in NumberTheory/DiophantineApproximation/Basic.lean, with denominator H+1. The original Dirichlet memoir was not checked; no historical priority claim is made.
- J. E. Marsden and M. West, “Discrete mechanics and variational integrators,” Acta Numerica 10 (2001), 357–514, doi:10.1017/S096249290100006X. Publisher abstract checked for variational-integrator context only, not as evidence for this arithmetic classification or bound.

## Implementation and build evidence

ContinuantResonance.lean imports the native continuant and classical RealEvaluation/Mathlib only in the isolated candidate. Key endpoints: native_continuant_sine, coeff_eq, normalized, resonance_angle, exact_resonance, finite_horizon, endpoint_affine, nonresonant_unique, arbitrarily_small, no_uniform_inverse_bound. See build.log and the raw axioms.log. Initial elaboration iterations hit unfolding, rewrite and inequality-instance mismatches; these are fixed in the final replay. No full-project build or host verification is claimed.

## Result and remaining obligations

The stated comparison-side obligation is solved as a candidate. No new required sub-obligation was identified after duplicate search; no child issue was created. Exact resonance periods at all horizons, uniform estimates on a restricted subset of horizons, and physical step identification are not asserted. Independent review precedes integration.

## Integration and paper placement

Place under the classical Mathlib bridge, and cross-reference P73 from the action/continuant and finite-to-continuum sections. Preserve the native import graph and distinguish fixed-horizon exact recovery from the absence of horizon-uniform stability. Do not equate classical modal rotation with actual Ω transport. Update the catalogue and record the released commit and host evidence only after independent verification and actual integration.
