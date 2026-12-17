import Bridge.HeightKMS.HeightKMS
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
-- CL-25 (claim 0798d1711b6a46518f121147d14d4d25): accepted candidate file candidates/CL-25/0798d1711b6a46518f121147d14d4d25/FiniteMoment.lean, body verbatim; integrated as comparison module Bridge.HeightKMS.FiniteMoment.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open scoped BigOperators
namespace CNNAComparison.CL25

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

noncomputable section

def defect (v : A) := 1 - v * star v

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem defect_star (v : A) : star (defect v) = defect v := by
    simp only [defect, star_sub, star_one, star_mul, star_star]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem defect_sq (v : A) (hv : star v * v = 1) : defect v * defect v = defect v := by
    have h : (v * star v) * (v * star v) = v * star v := by
        rw [mul_assoc, ← mul_assoc (star v), hv, one_mul]
    simp only [defect, sub_mul, mul_sub, one_mul, mul_one, h, sub_self, sub_zero]

def averagePoly (v : A) (r : ℝ) (n : ℕ) : A := ∑ i ∈ Finset.range n, r^i • v^i

def weight (b : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, b^i

omit [StarModule ℝ A] in
theorem star_power_cut (v P : A) (r : ℝ) (hr : star v * P = r • P) (n : ℕ) :
        (star v)^n * P = r^n • P := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_assoc, ih, mul_smul_comm, hr, smul_smul, pow_succ]

theorem poly_star_cut (v P : A) (r : ℝ) (hr : star v * P = r • P) (n : ℕ) :
        star (averagePoly v r n) * P = weight (r*r) n • P := by
    induction n with
    | zero => simp [averagePoly, weight]
    | succ n ih =>
        rw [averagePoly, Finset.sum_range_succ, star_add, add_mul, ← averagePoly, ih,
            star_smul, star_trivial, star_pow, smul_mul_assoc, star_power_cut v P r hr,
            smul_smul, ← mul_pow]
        simp only [weight, Finset.sum_range_succ, add_smul]

omit [StarModule ℝ A] in
theorem poly_defect_cut (v P : A) (r : ℝ) (hr : star v * P = r • P) (n : ℕ) :
        averagePoly v r n * (defect v * P) = P - r^n • (v^n * P) := by
    induction n with
    | zero => simp [averagePoly]
    | succ n ih =>
        have hd : defect v * P = P - r • (v * P) := by
            rw [defect, sub_mul, one_mul, mul_assoc, hr, mul_smul_comm]
        rw [averagePoly, Finset.sum_range_succ, add_mul, ← averagePoly, ih, hd,
            smul_mul_assoc, mul_sub, mul_smul_comm, smul_sub, smul_smul, ← mul_assoc,
            ← pow_succ, ← pow_succ]
        abel

theorem comparison_positive (φ : State A) (v P : A) (r : ℝ)
        (hv : star v * v = 1) (hs : star P = P) (hp : P * P = P)
        (hr : star v * P = r • P) (n : ℕ) :
        weight (r*r) n * φ.eval P ≤
        φ.eval (averagePoly v r n * defect v * star (averagePoly v r n)) +
            weight (r*r) n * φ.eval (v^n * (star v)^n) := by
    let W := averagePoly v r n
    let c := weight (r*r) n
    let Q := W * defect v * star W + c • (v^n * (star v)^n)
    have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => pow_nonneg (mul_self_nonneg r) i
    have hQP : Q * P = c • P := by
        dsimp only [Q, W, c]
        rw [add_mul, mul_assoc (averagePoly v r n * defect v), poly_star_cut _ _ _ hr,
            mul_smul_comm, mul_assoc (averagePoly v r n), poly_defect_cut _ _ _ hr,
            smul_mul_assoc, mul_assoc, star_power_cut _ _ _ hr, mul_smul_comm,
            smul_sub]
        abel
    have hQs : star Q = Q := by
        simp only [Q, star_add, star_mul, star_star, star_smul, star_trivial, star_pow, defect_star, mul_assoc]
    have hPQ : P * Q = c • P := by
        simpa only [star_mul, hs, hQs, star_smul, star_trivial] using congrArg star hQP
    let h : A := 1 - P
    have hh : star h = h := by simp only [h, star_sub, star_one, hs]
    have hcomp : h * Q * h = Q - c • P := by
        simp only [h, sub_mul, mul_sub, one_mul, mul_one, hQP, hPQ, smul_mul_assoc, hp]
        abel
    let Y := defect v * star W * h
    let Z := (star v)^n * h
    have hsplit : h * Q * h = star Y * Y + c • (star Z * Z) := by
        have hy : star Y * Y = h * (W * defect v * star W) * h := by
            simp only [Y, star_mul, star_star, hh, defect_star]
            calc
              (h * (W * defect v)) * (defect v * star W * h) =
                  (h * W) * (defect v * defect v) * star W * h := by simp only [mul_assoc]
              _ = h * (W * defect v * star W) * h := by rw [defect_sq v hv]; simp only [mul_assoc]
        have hz : star Z * Z = h * (v^n * (star v)^n) * h := by
            simp only [Z, star_mul, star_pow, star_star, hh, mul_assoc]
        rw [hy, hz]
        simp only [Q, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    have hpos : 0 ≤ φ.eval (Q - c • P) := by
        rw [← hcomp, hsplit, map_add, LinearMap.map_smul, smul_eq_mul]
        exact add_nonneg (φ.positive Y) (mul_nonneg hc (φ.positive Z))
    simp only [Q, W, c, map_sub, map_add, LinearMap.map_smul, smul_eq_mul] at hpos
    exact sub_nonneg.mp hpos

end
end CNNAComparison.CL25

#print axioms CNNAComparison.CL25.comparison_positive
