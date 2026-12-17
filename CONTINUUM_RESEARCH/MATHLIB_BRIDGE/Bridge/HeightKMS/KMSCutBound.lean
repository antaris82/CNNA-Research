import Bridge.HeightKMS.FiniteMoment
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
-- CL-25 (claim 0798d1711b6a46518f121147d14d4d25): accepted candidate file candidates/CL-25/0798d1711b6a46518f121147d14d4d25/KMSCutBound.lean, body verbatim; integrated as comparison module Bridge.HeightKMS.KMSCutBound.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open scoped BigOperators Topology
open Filter
namespace CNNAComparison.CL25

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

noncomputable section

def DiagonalMoments (φ : State A) (v : A) (b : ℝ) :=
    ∀ i j : ℕ, φ.eval (v^i * (star v)^j) = if i = j then b^i else 0

omit [StarModule ℝ A] in
theorem defect_moment (φ : State A) (v : A) (b : ℝ) (h : DiagonalMoments φ v b) (i j : ℕ) :
        φ.eval (v^i * defect v * (star v)^j) = if i = j then (1-b) * b^i else 0 := by
    have hh : v^i * (v * star v) * (star v)^j = v^(i+1) * (star v)^(j+1) := by
        rw [pow_succ, pow_succ']
        simp only [mul_assoc]
    rw [defect, mul_sub, mul_one, sub_mul, φ.eval.map_sub, hh, h i j, h (i+1) (j+1)]
    by_cases hij : i = j
    · simp only [hij, ite_true, pow_succ]
      ring
    · have h' : i+1 ≠ j+1 := fun e => hij (Nat.succ.inj e)
      simp only [ite_eq_right hij, ite_eq_right h', sub_zero]

theorem finite_defect_value (φ : State A) (v : A) (r b : ℝ)
        (h : DiagonalMoments φ v b) (n : ℕ) :
        φ.eval (averagePoly v r n * defect v * star (averagePoly v r n)) =
            (1-b) * weight (r*r*b) n := by
    simp only [averagePoly, star_sum, star_smul, star_trivial, star_pow, Finset.sum_mul,
        Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, LinearMap.map_smul, smul_eq_mul,
        defect_moment φ v b h, weight, mul_ite, mul_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq_of_mem' (Finset.range n) i _ hi]
    rw [mul_pow, mul_pow]
    ring

theorem weight_limit (b : ℝ) (hb : 0 ≤ b) (hb' : b < 1) :
        Tendsto (weight b) atTop (𝓝 (1/(1-b))) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').sub_const 1
    have h' := h.div_const (b - 1)
    convert h' using 1
    · funext n
      exact geom_sum_eq (ne_of_lt hb') n
    · congr 1
      field_simp [ne_of_lt (sub_neg.mpr hb'), ne_of_gt (sub_pos.mpr hb')]
      ring


theorem finite_joint_cut_bound (φ : State A) (v P : A) (r : ℝ)
        (hb : r*r < 1) (hv : star v * v = 1) (hs : star P = P) (hp : P * P = P)
        (hr : star v * P = r • P) (hm : DiagonalMoments φ v (r*r))
        (n : ℕ) (hn : 0 < n) :
        φ.eval P ≤ (1-r*r)/(1+r*r) + (2/(1+r*r))*(r*r)^n := by
    let b := r*r
    change φ.eval P ≤ (1-b)/(1+b) + (2/(1+b))*b^n
    have h0 : 0 ≤ b := mul_self_nonneg r
    have h1 : b < 1 := hb
    have h2 : b*b < 1 := by nlinarith
    have hc : 0 < weight b n := by
        have hle : b^0 ≤ weight b n :=
            Finset.single_le_sum (f := fun i => b^i)
              (fun i _ => pow_nonneg h0 i) (Finset.mem_range.mpr hn)
        rw [pow_zero] at hle
        linarith
    have he : (1-b) * weight (b*b) n =
            weight b n * ((1-b)/(1+b)*(1+b^n)) := by
        rw [weight, geom_sum_eq (ne_of_lt h2), weight, geom_sum_eq (ne_of_lt h1), mul_pow]
        have hbp : b+1 ≠ 0 := by linarith
        have hbm : b-1 ≠ 0 := ne_of_lt (sub_neg.mpr h1)
        have hbb : b*b-1 = (b-1)*(b+1) := by ring
        rw [hbb, show 1+b = b+1 by ring]
        field_simp [hbp, hbm]
        ring
    have hcomp := comparison_positive φ v P r hv hs hp hr n
    rw [finite_defect_value φ v r (r*r) hm, hm n n, ite_eq_left rfl] at hcomp
    change weight b n * φ.eval P ≤ (1-b)*weight (b*b) n + weight b n*b^n at hcomp
    rw [he, ← mul_add] at hcomp
    have hv' := (mul_le_mul_iff_right₀ hc).mp hcomp
    calc φ.eval P ≤ (1-b)/(1+b)*(1+b^n) + b^n := hv'
         _ = (1-b)/(1+b) + (2/(1+b))*b^n := by
            have hh : 1+b ≠ 0 := by linarith
            field_simp [hh]
            ring

theorem joint_cut_bound (φ : State A) (v P : A) (r : ℝ)
        (hb : r*r < 1) (hv : star v * v = 1) (hs : star P = P) (hp : P * P = P)
        (hr : star v * P = r • P) (hm : DiagonalMoments φ v (r*r)) :
        φ.eval P ≤ (1-r*r)/(1+r*r) := by
    let b := r*r
    change φ.eval P ≤ (1-b)/(1+b)
    have h0 : 0 ≤ b := mul_self_nonneg r
    have h1 : b < 1 := hb
    have h2 : b*b < 1 := by nlinarith
    have hlin := (weight_limit b h0 h1).mul_const (φ.eval P)
    have hlim := ((weight_limit (b*b) (mul_self_nonneg b) h2).const_mul (1-b)).add
        ((weight_limit b h0 h1).mul (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1))
    have hle := le_of_tendsto_of_tendsto' hlin hlim (fun n => by
        have hn := comparison_positive φ v P r hv hs hp hr n
        rw [finite_defect_value φ v r (r*r) hm, hm n n, ite_eq_left rfl] at hn
        exact hn)
    rw [mul_zero, add_zero] at hle
    have hn : 0 < 1-b := sub_pos.mpr h1
    have hm' : 0 < 1+b := by linarith
    have hk : (1-b) * (1/(1-b*b)) = 1/(1+b) := by
        rw [show 1-b*b = (1-b)*(1+b) by ring]
        field_simp [ne_of_gt hn, ne_of_gt hm']
    rw [hk] at hle
    have he : 1/(1-b)*φ.eval P = φ.eval P/(1-b) := by ring
    rw [he] at hle
    have hfin := (div_le_iff₀ hn).mp hle
    calc φ.eval P ≤ (1/(1+b))*(1-b) := hfin
         _ = (1-b)/(1+b) := by ring

end
end CNNAComparison.CL25

#print axioms CNNAComparison.CL25.defect_moment
#print axioms CNNAComparison.CL25.finite_defect_value
#print axioms CNNAComparison.CL25.joint_cut_bound

#print axioms CNNAComparison.CL25.finite_joint_cut_bound
