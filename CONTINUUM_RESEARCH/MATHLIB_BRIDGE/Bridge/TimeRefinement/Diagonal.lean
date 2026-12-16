import Bridge.TimeRefinement.Dyadic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Basic
-- CL-64 (claim 2c026d541cf14341913ade1eb01aa002): accepted candidate Diagonal.lean, body verbatim; integrated as comparison module Bridge.TimeRefinement.Diagonal.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open Filter
open scoped ENNReal Topology

namespace CNNA.P72

noncomputable abbrev EnergySpace (I : Type*) := lp (fun _ : I => ℂ) 2

section
variable {I : Type*}

private theorem two_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num

private theorem coeff_mem (m : I → ℂ) (hm : ∀ i, ‖m i‖ = 1) (x : EnergySpace I) :
    Memℓp (fun i => m i * x i) 2 :=
    (lp.memℓp x).mono' fun i => by rw [norm_mul, hm, one_mul]

noncomputable def diagonal (m : I → ℂ) (hm : ∀ i, ‖m i‖ = 1) :
    EnergySpace I →L[ℂ] EnergySpace I :=
    ({ toFun := fun x => ⟨fun i => m i * x i, coeff_mem m hm x⟩
       map_add' := fun x y => by ext i; exact mul_add _ _ _
       map_smul' := fun a x => by ext i; change m i * (a * x i) = a * (m i * x i); ring } :
        EnergySpace I →ₗ[ℂ] EnergySpace I).mkContinuous 1 fun x => by
            rw [one_mul]
            exact lp.norm_mono two_ne_zero fun i => by
                change ‖m i * x i‖ ≤ ‖x i‖
                rw [norm_mul, hm, one_mul]

theorem diagonal_apply (m : I → ℂ) (hm : ∀ i, ‖m i‖ = 1) (x : EnergySpace I) (i : I) :
    diagonal m hm x i = m i * x i := rfl

theorem diagonal_isometry (m : I → ℂ) (hm : ∀ i, ‖m i‖ = 1) (x : EnergySpace I) :
    ‖diagonal m hm x‖ = ‖x‖ := by
    have hh (i : I) : ‖diagonal m hm x i‖ = ‖x i‖ := by rw [diagonal_apply, norm_mul, hm, one_mul]
    exact le_antisymm (lp.norm_mono two_ne_zero fun i => (hh i).le)
        (lp.norm_mono two_ne_zero fun i => (hh i).ge)

noncomputable def step (w : I → ℝ) (k : ℝ) : EnergySpace I →L[ℂ] EnergySpace I :=
    diagonal (fun i => cayley (k*w i)) (fun _ => norm_cayley _)

noncomputable def refined (w : I → ℝ) (t : ℝ) (j : ℕ) : EnergySpace I →L[ℂ] EnergySpace I :=
    diagonal (fun i => dyadic (t*w i) j) (fun _ => norm_dyadic _ _)

noncomputable def flow (w : I → ℝ) (t : ℝ) : EnergySpace I →L[ℂ] EnergySpace I :=
    diagonal (fun i => phase (t*w i)) (fun _ => norm_phase _)

theorem refined_apply_iterate (w : I → ℝ) (t : ℝ) (j : ℕ) (x : EnergySpace I) :
    refined w t j x = (step w (t/(2*(2:ℝ)^j)))^[2^j] x := by
    have h (k : ℝ) (n : ℕ) (i : I) :
        (step w k)^[n] x i = cayley (k*w i)^n * x i := by
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Function.iterate_succ_apply', step, diagonal_apply]
            change cayley (k*w i) * (step w k)^[n] x i = _
            rw [ih, pow_succ', mul_assoc]
    ext i
    rw [h, refined, diagonal_apply, dyadic]
    congr 3
    ring

theorem norm_sq_sum (x : EnergySpace I) : ‖x‖^2 = ∑' i, ‖x i‖^2 := by
    have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h := lp.norm_rpow_eq_tsum (by rw [hp]; norm_num) x
    simpa only [hp, ← Real.rpow_natCast, Nat.cast_ofNat] using h

theorem norm_sq_summable (x : EnergySpace I) : Summable fun i => ‖x i‖^2 := by
    have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h := (lp.memℓp x).summable (by rw [hp]; norm_num)
    simpa only [hp, ← Real.rpow_natCast, Nat.cast_ofNat] using h

theorem strong_refinement (w : I → ℝ) (t : ℝ) (x : EnergySpace I) :
    Tendsto (fun j => refined w t j x) atTop (𝓝 (flow w t x)) := by
    let d (j : ℕ) := refined w t j x - flow w t x
    have hd (j : ℕ) (i : I) : d j i = (dyadic (t*w i) j - phase (t*w i)) * x i := by
        change dyadic (t*w i) j * x i - phase (t*w i) * x i = _
        rw [sub_mul]
    have h₀ (i : I) : Tendsto (fun j => ‖d j i‖^2) atTop (𝓝 0) := by
        have h := (((dyadic_tendsto (t*w i)).sub_const (phase (t*w i))).mul_const (x i)).norm.pow 2
        simpa only [hd, sub_self, zero_mul, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using h
    have hdom (j : ℕ) (i : I) : ‖(‖d j i‖^2 : ℝ)‖ ≤ 4 * ‖x i‖^2 := by
        rw [Real.norm_of_nonneg (sq_nonneg _), hd, norm_mul, mul_pow]
        have h := norm_sub_le (dyadic (t*w i) j) (phase (t*w i))
        rw [norm_dyadic, norm_phase] at h
        gcongr
        norm_num at h ⊢
        nlinarith [norm_nonneg (dyadic (t*w i) j - phase (t*w i))]
    have hs := tendsto_tsum_of_dominated_convergence ((norm_sq_summable x).mul_left 4)
        h₀ (.of_forall hdom)
    have hsq : Tendsto (fun j => ‖d j‖^2) atTop (𝓝 (0:ℝ)) := by
        simpa only [norm_sq_sum, tsum_zero] using hs
    have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have hnorm : Tendsto (fun j => ‖d j‖) atTop (𝓝 (0:ℝ)) := by
        simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hn
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

theorem moment_certificate (w : I → ℝ) (t : ℝ) (j : ℕ) (x y : EnergySpace I)
    (hy : ∀ i, ‖y i‖ = |w i|^3 * ‖x i‖) :
    ‖refined w t j x - flow w t x‖ ≤ (|t|^3 / (12*(4:ℝ)^j)) * ‖y‖ := by
    let C := |t|^3 / (12*(4:ℝ)^j)
    have hC : 0 ≤ C := by positivity
    have h := lp.norm_mono two_ne_zero
        (x := refined w t j x - flow w t x) (y := (C : ℂ) • y) (fun i => by
        change ‖dyadic (t*w i) j * x i - phase (t*w i) * x i‖ ≤ ‖(C:ℂ) * y i‖
        rw [← sub_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC, hy]
        apply (mul_le_mul_of_nonneg_right (dyadic_certificate _ _) (norm_nonneg _)).trans
        apply le_of_eq
        simp only [abs_mul, mul_pow, C]
        ring)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] at h
    exact h

theorem frozen_zero_mode (w : I → ℝ) (t : ℝ) (j : ℕ) (x : EnergySpace I) (i : I)
    (hi : w i = 0) : refined w t j x i = x i ∧ flow w t x i = x i := by
    simp only [refined, flow, diagonal_apply, hi, mul_zero, dyadic_zero, phase_zero, one_mul, and_self]

end
end CNNA.P72
