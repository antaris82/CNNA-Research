import Bridge.TimeRefinement.CayleyBound
import Mathlib.Analysis.SpecificLimits.Basic
-- CL-64 (claim 2c026d541cf14341913ade1eb01aa002): accepted candidate Dyadic.lean, body verbatim; integrated as comparison module Bridge.TimeRefinement.Dyadic.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open Filter
open scoped Topology

namespace CNNA.P72

noncomputable def dyadic (v : ℝ) (j : ℕ) : ℂ :=
    cayley (v/(2*(2:ℝ)^j)) ^ (2^j : ℕ)

theorem norm_dyadic (v : ℝ) (j : ℕ) : ‖dyadic v j‖ = 1 := by
    rw [dyadic, norm_pow, norm_cayley, one_pow]

theorem dyadic_zero (j : ℕ) : dyadic 0 j = 1 := by
    simp only [dyadic, zero_div, cayley_zero, one_pow]

private theorem unit_pow_sub (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ n * ‖a-b‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show a^(n+1)-b^(n+1) = a*(a^n-b^n)+(a-b)*b^n by simp only [pow_succ]; ring]
        apply (norm_add_le _ _).trans
        rw [norm_mul, norm_mul, norm_pow, ha, hb, one_pow, mul_one, one_mul, Nat.cast_succ,
            add_mul, one_mul]
        exact add_le_add_left ih _

theorem dyadic_successor (v : ℝ) (j : ℕ) :
    dist (dyadic v j) (dyadic v (j+1)) ≤ (|v|^3/16) * (1/4:ℝ)^j := by
    let u : ℝ := v/(4*(2:ℝ)^j)
    have h₁ : v/(2*(2:ℝ)^j) = 2*u := by
        dsimp only [u]
        field_simp
        ring
    have h₂ : v/(2*(2:ℝ)^(j+1)) = u := by
        rw [pow_succ]
        congr 1
        ring
    rw [dist_eq_norm, dyadic, dyadic, h₁, h₂, pow_succ' 2 j, pow_mul]
    apply (unit_pow_sub _ _ (norm_cayley _) (by rw [norm_pow, norm_cayley, one_pow]) _).trans
    apply (mul_le_mul_of_nonneg_left (doubling_cubic u) (by positivity)).trans
    have hpow : (4:ℝ)^j = ((2:ℝ)^j)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    dsimp only [u]
    rw [Nat.cast_pow, Nat.cast_ofNat, abs_div, abs_of_nonneg (by positivity : 0 ≤ 4*(2:ℝ)^j),
      div_pow, mul_pow, div_pow, one_pow, hpow]
    apply le_of_eq
    field_simp ; ring

theorem dyadic_cauchy (v : ℝ) : CauchySeq (dyadic v) :=
    cauchySeq_of_le_geometric _ _ (by norm_num : (1/4:ℝ) < 1) (dyadic_successor v)

noncomputable def phase (v : ℝ) : ℂ :=
    (cauchySeq_tendsto_of_complete (dyadic_cauchy v)).choose

theorem dyadic_tendsto (v : ℝ) : Tendsto (dyadic v) atTop (𝓝 (phase v)) :=
    (cauchySeq_tendsto_of_complete (dyadic_cauchy v)).choose_spec

theorem phase_zero : phase 0 = 1 :=
    tendsto_nhds_unique (dyadic_tendsto 0) (by
        rw [show dyadic 0 = fun _ => 1 from funext dyadic_zero]; exact tendsto_const_nhds)

theorem norm_phase (v : ℝ) : ‖phase v‖ = 1 :=
    tendsto_nhds_unique ((dyadic_tendsto v).norm)
        (by simpa only [norm_dyadic] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))))

theorem dyadic_certificate (v : ℝ) (j : ℕ) :
    ‖dyadic v j - phase v‖ ≤ |v|^3/(12*(4:ℝ)^j) := by
    have h := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/4:ℝ) < 1)
        (dyadic_successor v) (dyadic_tendsto v) j
    rw [dist_eq_norm] at h
    convert h using 1
    rw [div_pow, one_pow]
    field_simp ; ring

end CNNA.P72
