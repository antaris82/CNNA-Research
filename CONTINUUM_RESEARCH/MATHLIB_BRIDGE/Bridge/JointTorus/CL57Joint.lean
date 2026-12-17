import Bridge.JointTorus.CL57Scalar
import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecificLimits.Basic
-- CL-57 (claim 4ed688b3197043bf9351a9c862617eab): accepted candidate file candidates/CL-57/4ed688b3197043bf9351a9c862617eab/CL57Joint.lean, body verbatim; integrated as comparison module Bridge.JointTorus.CL57Joint.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.
namespace CL57
noncomputable section

private def QuadraticCoord (d : ℕ) (z : ℂ) : Prop :=
    ∃ a b : ℚ, z.re = (a : ℝ) ∧ z.im = (b : ℝ)*Real.sqrt d

private theorem coord_mul (d : ℕ) {z w : ℂ}
    (hz : QuadraticCoord d z) (hw : QuadraticCoord d w) : QuadraticCoord d (z*w) := by
    obtain ⟨a,b,ha,hb⟩ := hz
    obtain ⟨c,e,hc,he⟩ := hw
    have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)
    refine ⟨a*c-b*e*d,a*e+b*c,?_,?_⟩
    · rw [Complex.mul_re,ha,hb,hc,he]
      push_cast
      calc
        _ = (a : ℝ)*c-((b : ℝ)*e)*(Real.sqrt d*Real.sqrt d) := by ring
        _ = _ := by rw [hs]
    · rw [Complex.mul_im,ha,hb,hc,he]
      push_cast
      ring

private theorem coord_pow (d : ℕ) (z : ℂ) (h : QuadraticCoord d z) (n : ℕ) :
    QuadraticCoord d (z^n) := by
    induction n with
    | zero => exact ⟨1,0,by norm_num,by norm_num⟩
    | succ n ih => rw [pow_succ]; exact coord_mul d ih h

private theorem coord_star (d : ℕ) (z : ℂ) (h : QuadraticCoord d z) :
    QuadraticCoord d (star z) := by
    obtain ⟨a,b,ha,hb⟩ := h
    exact ⟨a,-b,by simpa only [Complex.star_def,Complex.conj_re] using ha,
        by simp only [Complex.star_def,Complex.conj_im,hb,Rat.cast_neg,neg_mul]⟩

private theorem mul_star_multiplier (s : Bool) : multiplier s * star (multiplier s) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,multiplier_normSq,Complex.ofReal_one]

private theorem inv_multiplier (s : Bool) : (multiplier s)⁻¹ = star (multiplier s) := by
    exact (inv_eq_of_mul_eq_one_right (mul_star_multiplier s))

private theorem multiplier_coords (s : Bool) :
    QuadraticCoord (if s then 2 else 26) (multiplier s) := by
    cases s
    · rw [multiplier_exact_false]
      exact ⟨25/27,2/27,by norm_num,by norm_num; ring⟩
    · rw [multiplier_exact_true]
      exact ⟨7/9,4/9,by norm_num,by norm_num; ring⟩

private theorem multiplier_zcoords (s : Bool) (n : ℤ) :
    QuadraticCoord (if s then 2 else 26) (multiplier s ^ n) := by
    cases n with
    | ofNat n => exact coord_pow _ _ (multiplier_coords s) n
    | negSucc n =>
        rw [zpow_negSucc,← inv_pow,inv_multiplier]
        exact coord_pow _ _ (coord_star _ _ (multiplier_coords s)) _

private theorem no_integer_root (s : Bool) (n : ℤ) (h : multiplier s ^ n = 1) : n = 0 := by
    cases n with
    | ofNat n =>
        by_cases hn : n = 0
        · rw [hn]; rfl
        · exact (no_positive_root s n (Nat.pos_of_ne_zero hn) h).elim
    | negSucc n =>
        rw [zpow_negSucc, inv_eq_one] at h
        exact (no_positive_root s (n+1) (Nat.succ_pos n) h).elim

private theorem sqrt_intersection_zero (b e : ℚ)
    (h : (b : ℝ)*Real.sqrt 26 = (e : ℝ)*Real.sqrt 2) : b = 0 := by
    by_contra hb
    have hs : Real.sqrt (26 : ℝ) = Real.sqrt 13 * Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 13)]
        norm_num
    have h2 := Real.sqrt_ne_zero'.2 (by norm_num : (0:ℝ) < 2)
    rw [hs,← mul_assoc] at h
    have he := mul_right_cancel₀ h2 h
    have h13 : Irrational (Real.sqrt (13:ℝ)) :=
        Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 13)
    apply h13
    refine ⟨e/b, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hb : (b : ℝ) ≠ 0)).2
    rw [mul_comm,he]

theorem zpow_modulus_one (s : Bool) (n : ℤ) : ‖multiplier s ^ n‖ = 1 := by
    rw [norm_zpow,multiplier_norm,one_zpow]

private theorem real_zpow_forces_zero (s : Bool) (n : ℤ)
    (h : (multiplier s ^ n).im = 0) : n = 0 := by
    let z := multiplier s ^ n
    have hs : z*star z=1 := by
        rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,zpow_modulus_one,one_pow,Complex.ofReal_one]
    have hc : star z = z := by
        apply Complex.ext
        · rw [Complex.star_def,Complex.conj_re]
        · rw [Complex.star_def,Complex.conj_im,show z.im = 0 from h,neg_zero]
    rw [hc,← pow_two] at hs
    have hz : multiplier s ^ (n*2) = 1 := by
        rw [zpow_mul]
        exact hs
    have hn := no_integer_root s _ hz
    omega

theorem actual_character_independence (m n : ℤ) (h : multiplier false^m * multiplier true^n = 1) :
    m = 0 ∧ n = 0 := by
    have hn : multiplier true ^ n ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.mp
        (by rw [multiplier_norm]; norm_num))
    have heq : multiplier false^m = multiplier true ^ (-n) := by
        rw [zpow_neg,inv_eq_one_div,eq_div_iff hn]
        exact h
    obtain ⟨_,b,_,hb⟩ := multiplier_zcoords false m
    obtain ⟨_,e,_,he⟩ := multiplier_zcoords true (-n)
    change (multiplier false^m).im = (b : ℝ)*Real.sqrt 26 at hb
    change (multiplier true^(-n)).im = (e : ℝ)*Real.sqrt 2 at he
    have hq := sqrt_intersection_zero b e (hb.symm.trans ((congrArg Complex.im heq).trans he))
    have hzero : (multiplier false^m).im = 0 := by rw [hb,hq,Rat.cast_zero,zero_mul]
    have hm := real_zpow_forces_zero false m hzero
    rw [hm,zpow_zero,one_mul] at h
    exact ⟨hm,no_integer_root true n h⟩

open Filter
open scoped BigOperators Topology

def jointCharacter (m n : ℤ) : ℂ := multiplier false ^ m * multiplier true ^ n

theorem actual_character_means_zero (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, jointCharacter m n ^ k) / (N : ℂ)) atTop (𝓝 0) := by
    have hz : jointCharacter m n ≠ 1 := fun e => by
        obtain ⟨hm,hn⟩ := actual_character_independence m n e
        exact h.elim (fun h => h hm) (fun h => h hn)
    have hu : ‖jointCharacter m n‖ = 1 := by
        rw [jointCharacter,norm_mul,zpow_modulus_one,zpow_modulus_one,one_mul]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖jointCharacter m n - 1‖))
    intro N
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (finite_fourier_bound _ hz hu N) (Nat.cast_nonneg N)

end
end CL57
