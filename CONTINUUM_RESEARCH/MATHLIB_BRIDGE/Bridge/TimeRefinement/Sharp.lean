import Bridge.TimeRefinement.Diagonal
import Mathlib.Analysis.SpecificLimits.Normed
-- CL-64 (claim 2c026d541cf14341913ade1eb01aa002): accepted candidate Sharp.lean, body verbatim; integrated as comparison module Bridge.TimeRefinement.Sharp.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open Filter
open scoped ENNReal Topology

namespace CNNA.P72

private theorem cayley_inverse (u : ℝ) (hu : u ≠ 0) :
    cayley u = ((u⁻¹ : ℝ) - Complex.I) / ((u⁻¹ : ℝ) + Complex.I) := by
    have hz : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    have hd : (1 : ℂ) + axis u ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp [axis, Complex.mul_re] at this
    have he : (((u⁻¹ : ℝ) : ℂ) + Complex.I) ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp at this
    rw [cayley]
    push_cast
    unfold axis at hd ⊢
    field_simp [hd, he, hz]

private theorem cayley_at_infinite {u : ℕ → ℝ}
    (hu : Tendsto (fun n => |u n|) atTop atTop) :
    Tendsto (fun n => cayley (u n)) atTop (𝓝 (-1)) := by
    have hi : Tendsto (fun n => (u n)⁻¹) atTop (𝓝 0) := by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        have hh := tendsto_inv_atTop_zero.comp hu
        simpa only [Function.comp_def, sub_zero, Real.norm_eq_abs, abs_inv] using hh
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hi
    have h := (hc.sub_const Complex.I).div (hc.add_const Complex.I) (by simp)
    have hz : ∀ᶠ n in atTop, u n ≠ 0 := by
        filter_upwards [hu.eventually_ge_atTop 1] with n hn
        intro he
        rw [he, abs_zero] at hn
        norm_num at hn
    have hq : Tendsto (fun n => ((↑((u n)⁻¹) : ℂ) - Complex.I) /
            ((↑((u n)⁻¹) : ℂ) + Complex.I)) atTop (𝓝 (-1)) := by
        change Tendsto (fun n => ((↑((u n)⁻¹) : ℂ) - Complex.I) /
            ((↑((u n)⁻¹) : ℂ) + Complex.I)) atTop
            (𝓝 ((↑(0:ℝ) - Complex.I) / (↑(0:ℝ) + Complex.I))) at h
        simpa using h
    exact hq.congr' (hz.mono fun n hn => (cayley_inverse (u n) hn).symm)

noncomputable def defect {I : Type*} (w : I → ℝ) (k : ℝ) :
    EnergySpace I →L[ℂ] EnergySpace I := step w (2*k) - (step w k).comp (step w k)

theorem defect_apply {I : Type*} (w : I → ℝ) (k : ℝ) (x : EnergySpace I) (i : I) :
    defect w k x i = (cayley (2*(k*w i)) - cayley (k*w i)^2) * x i := by
    change cayley ((2*k)*w i)*x i - cayley (k*w i)*(cayley (k*w i)*x i) = _
    rw [mul_assoc, pow_two, sub_mul, mul_assoc]

theorem defect_norm_le {I : Type*} (w : I → ℝ) (k : ℝ) : ‖defect w k‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖step w (2*k) x - step w k (step w k x)‖ ≤ 2 * ‖x‖
    apply (norm_sub_le _ _).trans
    simp only [step, diagonal_isometry, two_mul, le_refl]

theorem defect_norm_eq {I : Type*} (w : I → ℝ) (k : ℝ) (i : ℕ → I)
    (hi : Tendsto (fun n => |k*w (i n)|) atTop atTop) : ‖defect w k‖ = 2 := by
    classical
    apply le_antisymm (defect_norm_le _ _)
    have hi₂ : Tendsto (fun n => |2*(k*w (i n))|) atTop atTop := by
        rw [show (fun n => |2*(k*w (i n))|) = fun n => 2 * |k*w (i n)| from
            funext fun n => by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]]
        exact hi.const_mul_atTop (by norm_num)
    have ht := ((cayley_at_infinite hi₂).sub ((cayley_at_infinite hi).pow 2)).norm
    have ht₂ : Tendsto (fun n => ‖cayley (2*(k*w (i n))) - cayley (k*w (i n))^2‖)
            atTop (𝓝 (2:ℝ)) := by
        rw [show (-1:ℂ) - (-1)^2 = -2 by norm_num, norm_neg, Complex.norm_ofNat] at ht
        exact ht
    apply le_of_tendsto ht₂
    exact .of_forall fun n => by
        let e : EnergySpace I := lp.single 2 (i n) (1:ℂ)
        have he : ‖e‖ = 1 := (lp.norm_single (by norm_num) _ _).trans norm_one
        have h := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (defect w k e) (i n)
        rw [defect_apply, show e (i n) = 1 from lp.single_apply_self _ _ _, mul_one] at h
        simpa only [he, mul_one] using h.trans ((defect w k).le_opNorm e)

end CNNA.P72
