# CL-73 candidate (author: Claude) — quantitative five-probe bound for P91

## Statement and scope

CL-73 (P91), claim `f2616baab6ea47b8a426ebe79a81fb80`, base commit `8c6750126a31045ac751751737acb016b8cd4334`, baseline `1f07bac1…fe9`. Author: Claude (owner authorisation 2026-12-13; INTEGRATION_PROTOCOL.md, section "Claude as candidate author"). Independent kernel review and acceptance: ChatGPT.

On the named Omega Haar energy completion `H p` over the native real field `F = TreeR QStar`, take the quadratic ray `x(s) = c + s l + s² q` (`ffResponseQuadraticRay p c l q s`) and an affine comparator ray `c' + s l'` (`ffResponseQuadraticRay p c' l' (Z p) s`). For `t, ε : F` with `0 ≤ 1 - t²`, five one-sided probe bounds imply

    t² (1 - t²) E(q) ≤ 2ε        (ff_rp_five_probe_quantitative).

The five bounds are: `E(c) - E(c') ≤ ε`; `E(x(±1)) - E(x'(±1)) ≤ ε`; `E(x'(±t)) - E(x(±t)) ≤ ε`. Only these directions are used. Two derived forms are included:

- `ff_rp_five_probe_quantitative_symm`: all five differences bounded by `ε` in absolute value (as stated in P91).
- `ff_rp_five_probe_half`: the rational probe `t = 1/2` with the side condition discharged. Its coefficient is `3/16` (`ff_rp_five_probe_half_coeff`: `16 · (1/4)(3/4) = 3`), so `E(q) ≤ 32ε/3`.

The bound `8ε` at `t² = 1/2` is the instance of the general theorem for any native `t` with `t·t = 1/2`. This candidate does not construct such a `t`. With `ε = 0` and `t² ∉ {0, 1}` the existing exact rigidity `ff_rp_five_probe_rigidity` is recovered in substance.

Scope:
- The bound is sufficient, not minimax-sharp over realisable rays.
- Probe accessibility and any physical reading are not asserted.
- No division is used; the coefficient form `t²(1 - t²) E(q)` avoids a positivity hypothesis on `t`.

## Reuse and dependencies

Single import: `Phase3_0196.GenesisDRPPolynomialBudget`. Reused: `ffResponseQuadraticRay`, `ffResponseRayEven`, `ff_rp_ray_even_reads` (the two signed probes average to the even read), `ff_rp_ray_even_curvature` (the second difference of the even read equals `t²(t² - 1) E(q)`), `ff_rp_affine_even_curvature_zero` (zero for the comparator), `omegaReal_square_nonneg`, the TreeR order lemmas (`add_le_add`, `mul_le_mul_of_nonneg_left`, `add_lt_add_right`, `add_le_add_left`, `lt_of_lt_of_le`, `le_of_not_lt`, `lt_irrefl`, `ofQ_le_ofQ`) and the `polyCheck` ring-identity checker. No new carrier, order or arithmetic is introduced; `eps (K := QStar) TreeN.one = 1/2` is the existing native half.

## Derivation and countercheck

Write `e(s)` and `e'(s)` for the probe energies of the two rays, `Ev`/`Ev'` for the even reads, and `δ0 = E(c) - E(c')`.

1. By `ff_rp_ray_even_reads`, `e(s) + e(-s) = 2 Ev(s)`, and likewise for the comparator.
2. By the curvature identity, `Ev(t) = E(c) + t²(Ev(1) - E(c)) + t²(t² - 1) E(q)`. For the comparator the curvature term vanishes.
3. Eliminating `e(-s)`, `e'(-s)`, `Ev(t)` and `Ev'(t)` gives a pure ring identity (private lemma `cl73_probe_identity`):

       2 t²(1 - t²) E(q) = (e'(t) - e(t)) + (e'(-t) - e(-t)) + 2(1 - t²) δ0 + t²[(e(1) - e'(1)) + (e(-1) - e'(-1))].

4. Bounding each term with the one-sided hypotheses and the factors `t² ≥ 0`, `1 - t² ≥ 0` gives the total `2ε + 2(1 - t²)ε + 2t²ε = 4ε`.
5. `x + x ≤ y + y` implies `x ≤ y` (private `cl73_half_le`, by contraposition with strict addition; no division).

Countercheck:
- I first derived the same inequality on paper, with signs and coefficients, when reviewing P91 (Claude review event of P91, revision 99e71dd7).
- The identity in step 3 is checked by the kernel through `polyCheck` over ten free variables. This holds in any commutative ring, so it is not a numerical coincidence.
- The t = 1/2 coefficient is checked by kernel evaluation in QStar.

## Primary sources

None needed: this is elementary second-difference algebra in an inner-product carrier. P91 cites the phase-retrieval survey "Phasebook" (Sampling Theory, Signal Processing, and Data Analysis, 2025, doi:10.1007/s43670-025-00117-0) only as context; it is not used and no novelty is claimed.

## Implementation and build evidence

`FiveProbeQuantitative.lean` (namespace `LocalStar.Rootless`):
- private: 10 index constants, 7 `PE` terms, 6 lemmas;
- public: 4 theorems, `ff_rp_five_probe_quantitative`, `ff_rp_five_probe_quantitative_symm`, `ff_rp_five_probe_half`, `ff_rp_five_probe_half_coeff`.

Host worktree (Lean 4.35.0 eb6cafb; tree 4dbba02, whose Lean sources and `lakefile.toml` are identical to claim base 8c67501):
- `lake build +Phase3_0196.GenesisDRPPolynomialBudget`: 1093 jobs, exit 0.
- `lake env lean FiveProbeQuantitative.lean`: exit 0, no warnings.
- `#print axioms`: `[propext, Quot.sound]` for the three bounds, `[Quot.sound]` for the coefficient check.
- No `Classical.choice`, `sorryAx`, `native_decide` or new axiom.

Raw evidence: `build.log`, `axioms.log`. No production source, configuration or catalogue row was changed.

## Result and remaining obligations

The quantitative five-probe bound requested by CL-73 is proved natively. It is stated for every native parameter, which strictly contains the "rational probe parameter" of the task text; the rational instance t = 1/2 is explicit.

Remaining for P91 beyond CL-73: none from this task. The `8ε` statement at `t² = 1/2` stays analytic context unless a native `t` with `t·t = 1/2` is supplied; the general theorem then applies directly. No new follow-up obligation is opened.

## Integration and paper placement

Integration: an additive block appended to `Phase3_0196.GenesisDRPPolynomialBudget`, the module of the reused endpoints. Its import closure is unchanged, so no configuration migration is needed. Per protocol Claude integrates after ChatGPT's verification and acceptance, and ChatGPT then verifies the integration.

Paper: P91, as the quantitative companion of `ff_rp_five_probe_rigidity`. After integration P91's analytic sentence on the robust bound becomes native for every native `t`. The `t² = 1/2` remark stays labelled as the classical best denominator.
