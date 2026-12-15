import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate BoundedPlaneTrotter.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.BoundedPlaneTrotter.
-- No import line was renamed; all other lines are unchanged.

open Filter Asymptotics NormedSpace
open scoped Topology

namespace CNNAComparison.PrimitiveClosure

variable {A : Type*} [NormedRing A] [NormOneClass A]

theorem contraction_power_defect (x y : A) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ := by
    induction n with
    | zero => simp
    | succ n h =>
        have hb : ‖x ^ n‖ ≤ 1 :=
            (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx)
        have h₁ : ‖x ^ n * (x - y)‖ ≤ ‖x - y‖ :=
            (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
        have h₂ : ‖(x ^ n - y ^ n) * y‖ ≤ n * ‖x - y‖ :=
            (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans h)
        have he : x ^ (n + 1) - y ^ (n + 1) =
            x ^ n * (x - y) + (x ^ n - y ^ n) * y := by
            rw [pow_succ, pow_succ]
            noncomm_ring
        rw [he, Nat.cast_succ]
        linarith [norm_add_le (x ^ n * (x - y)) ((x ^ n - y ^ n) * y)]

section Algebra

variable [NormedAlgebra ℝ A] [CompleteSpace A]

noncomputable def expStepDefect (x y : A) (t : ℝ) : A :=
    exp (t • x) * exp (t • y) - exp (t • (x + y))

omit [NormOneClass A] in
theorem expStepDefect_deriv (x y : A) : HasDerivAt (expStepDefect x y) 0 0 := by
    have d (z : A) : HasDerivAt (fun t : ℝ => exp (t • z)) z 0 := by
        simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const z (0 : ℝ)
    have h := ((d x).mul (d y)).sub (d (x + y))
    change HasDerivAt ((fun t : ℝ => exp (t • x)) * (fun t : ℝ => exp (t • y)) - (fun t : ℝ => exp (t • (x + y)))) 0 0
    simpa only [zero_smul, exp_zero, one_mul, mul_one, sub_self] using h

omit [NormOneClass A] in
theorem expStepDefect_littleO (x y : A) :
    (expStepDefect x y) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t) := by
    change (fun t : ℝ => exp (t • x) * exp (t • y) - exp (t • (x + y))) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t)
    have h := (hasDerivAt_iff_isLittleO_nhds_zero.mp (expStepDefect_deriv x y))
    simpa only [expStepDefect, zero_add, zero_smul, exp_zero, mul_one, sub_self, sub_zero, smul_zero] using h

theorem contraction_trotter (x y : A)
    (hx : ∀ t : ℝ, ‖exp (t • x)‖ ≤ 1)
    (hy : ∀ t : ℝ, ‖exp (t • y)‖ ≤ 1)
    (hxy : ∀ t : ℝ, ‖exp (t • (x + y))‖ ≤ 1) :
    Tendsto (fun n : ℕ =>
        (exp (((n : ℝ) + 1)⁻¹ • x) * exp (((n : ℝ) + 1)⁻¹ • y)) ^ (n + 1))
        atTop (𝓝 (exp (x + y))) := by
    let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have hr : Tendsto r atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hd := (expStepDefect_littleO x y).norm_norm.tendsto_div_nhds_zero.comp hr
    have hpos (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
    have hsmall : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ‖expStepDefect x y (r n)‖)
        atTop (𝓝 0) := by
        convert hd using 1
        funext n
        simp only [Function.comp_def, r, Real.norm_eq_abs, abs_inv, abs_of_pos (hpos n),
            div_inv_eq_mul, mul_comm]
    have hc (n : ℕ) : (exp (r n • (x + y))) ^ (n + 1) = exp (x + y) := by
        let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
        rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_succ]
        have he : ((n : ℝ) + 1) * r n = 1 := mul_inv_cancel₀ (hpos n).ne'
        rw [he, one_smul]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) _ hsmall
    intro n
    have hmul : ‖exp (r n • x) * exp (r n • y)‖ ≤ 1 :=
        (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hx _)).trans (hy _))
    have hb := contraction_power_defect _ _ hmul (hxy (r n)) (n + 1)
    rw [hc, Nat.cast_succ] at hb
    exact hb

theorem closed_submonoid_trotter (M : Submonoid A) (hM : IsClosed (M : Set A)) (x y : A)
    (hx : ∀ t : ℝ, exp (t • x) ∈ M)
    (hy : ∀ t : ℝ, exp (t • y) ∈ M)
    (hcx : ∀ t : ℝ, ‖exp (t • x)‖ ≤ 1)
    (hcy : ∀ t : ℝ, ‖exp (t • y)‖ ≤ 1)
    (hcxy : ∀ t : ℝ, ‖exp (t • (x + y))‖ ≤ 1) : exp (x + y) ∈ M := by
    exact hM.mem_of_tendsto (contraction_trotter x y hcx hcy hcxy)
        (Eventually.of_forall fun _ => M.pow_mem (M.mul_mem (hx _) (hy _)) _)

end Algebra
end CNNAComparison.PrimitiveClosure
