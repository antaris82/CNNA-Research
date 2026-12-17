import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
-- CL-25 (claim 0798d1711b6a46518f121147d14d4d25): accepted candidate file candidates/CL-25/0798d1711b6a46518f121147d14d4d25/HeightKMS.lean, body verbatim; integrated as comparison module Bridge.HeightKMS.HeightKMS.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.CL25

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

structure State (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] where
    eval : A →ₗ[ℝ] ℝ
    one : eval 1 = 1
    positive : ∀ a : A, 0 ≤ eval (star a * a)

def HeightBalance (φ : State A) (β : ℝ) (u : A) :=
    φ.eval (u * star u) = Real.exp (-β) * φ.eval (star u * u)

theorem eval_projection_nonneg (φ : State A) (p : A)
        (hp : star p = p) (hpi : p * p = p) : 0 ≤ φ.eval p := by
    simpa only [hp, hpi] using φ.positive p

theorem unitary_height_balance_beta_zero (φ : State A) (β : ℝ) (u : A)
        (hu : star u * u = 1) (hu' : u * star u = 1)
        (hb : HeightBalance φ β u) : β = 0 := by
    dsimp [HeightBalance] at hb
    rw [hu, hu', φ.one, mul_one] at hb
    have h := Real.exp_injective (calc Real.exp (-β) = 1 := hb.symm
                                       _ = Real.exp 0 := Real.exp_zero.symm)
    linarith

theorem no_common_height_balance (φ : State A) (β : ℝ) (u s t : A)
        (hu : star u * u = 1) (hu' : u * star u = 1)
        (hs : star s * s = 1) (ht : star t * t = 1)
        (hst : star s * t = 0)
        (hbu : HeightBalance φ β u) (hbs : HeightBalance φ β s)
        (hbt : HeightBalance φ β t) : False := by
    have hts : star t * s = 0 := by
        simpa only [star_mul, star_star, star_zero] using congrArg star hst
    have hs2 : (s * star s) * (s * star s) = s * star s := by
        rw [mul_assoc, ← mul_assoc (star s), hs, one_mul]
    have ht2 : (t * star t) * (t * star t) = t * star t := by
        rw [mul_assoc, ← mul_assoc (star t), ht, one_mul]
    have hst2 : (s * star s) * (t * star t) = 0 := by
        rw [mul_assoc, ← mul_assoc (star s), hst, zero_mul, mul_zero]
    have hts2 : (t * star t) * (s * star s) = 0 := by
        rw [mul_assoc, ← mul_assoc (star t), hts, zero_mul, mul_zero]
    let p : A := 1 - s * star s - t * star t
    have hp : star p = p := by simp only [p, star_sub, star_one, star_mul, star_star]
    have hpi : p * p = p := by
        dsimp only [p]
        simp only [sub_mul, mul_sub, one_mul, mul_one, hs2, ht2, hst2, hts2, sub_zero]
        abel
    have hpos := eval_projection_nonneg φ p hp hpi
    have hb := unitary_height_balance_beta_zero φ β u hu hu' hbu
    simp only [HeightBalance, hb, neg_zero, Real.exp_zero, one_mul, hs, ht, φ.one] at hbs hbt
    simp only [p, map_sub, φ.one, hbs, hbt] at hpos
    norm_num at hpos

end CNNAComparison.CL25

#print axioms CNNAComparison.CL25.eval_projection_nonneg
#print axioms CNNAComparison.CL25.unitary_height_balance_beta_zero
#print axioms CNNAComparison.CL25.no_common_height_balance
