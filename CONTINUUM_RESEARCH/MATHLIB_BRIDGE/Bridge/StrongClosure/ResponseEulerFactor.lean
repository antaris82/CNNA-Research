import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate ResponseEulerFactor.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.ResponseEulerFactor.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.PrimitiveClosure

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def givens01 (c s : ℝ) : Mat3 :=
    !![c, -s, 0; s, c, 0; 0, 0, 1]

def givens02 (c s : ℝ) : Mat3 :=
    !![c, 0, -s; 0, 1, 0; s, 0, c]

def givens12 (c s : ℝ) : Mat3 :=
    !![1, 0, 0; 0, c, -s; 0, s, c]

theorem givens01_mul_transpose (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    givens01 c s * (givens01 c s).transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
        norm_num [givens01, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;> nlinarith

theorem givens02_mul_transpose (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    givens02 c s * (givens02 c s).transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
        norm_num [givens02, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;> nlinarith

theorem givens01_det (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (givens01 c s).det = 1 := by
    norm_num [givens01, Matrix.det_fin_three]
    nlinarith

theorem givens02_det (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (givens02 c s).det = 1 := by
    norm_num [givens02, Matrix.det_fin_three]
    nlinarith

theorem unit_pair_is_cos_sin (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = c ∧ Real.sin t = s := by
    have hc₁ : -1 ≤ c := by nlinarith [sq_nonneg (c + 1), sq_nonneg s]
    have hc₂ : c ≤ 1 := by nlinarith [sq_nonneg (c - 1), sq_nonneg s]
    have hs : Real.sin (Real.arccos c) = |s| := by
        rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hn : 0 ≤ s
    · exact ⟨Real.arccos c, Real.cos_arccos hc₁ hc₂, hs.trans (abs_of_nonneg hn)⟩
    · refine ⟨-Real.arccos c, ?_, ?_⟩
      · rw [Real.cos_neg, Real.cos_arccos hc₁ hc₂]
      · rw [Real.sin_neg, hs, abs_of_neg (lt_of_not_ge hn), neg_neg]

theorem align_unit_column (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∃ c s r : ℝ, c ^ 2 + s ^ 2 = 1 ∧ r ^ 2 + z ^ 2 = 1 ∧
        c * x + s * y = r ∧ -s * x + c * y = 0 := by
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hrz : r ^ 2 + z ^ 2 = 1 := by linarith
    by_cases hz : r = 0
    · have hx : x = 0 := by nlinarith [sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x]
      exact ⟨1, 0, r, by norm_num, hrz, by simp only [hx, hy, hz, mul_zero, add_zero],
          by simp only [hx, hy, mul_zero, add_zero]⟩
    · refine ⟨x/r, y/r, r, ?_, hrz, ?_, ?_⟩
      · field_simp
        linarith
      · field_simp
        nlinarith
      · field_simp
        ring

theorem residual_matrix_is_givens12 (B : Mat3) (hB : B.transpose * B = 1)
    (hd : B.det = 1) (h₀ : B 0 0 = 1) (h₁ : B 1 0 = 0) (h₂ : B 2 0 = 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ B = givens12 c s := by
    have h01 := congrArg (fun M : Mat3 => M 0 1) hB
    have h02 := congrArg (fun M : Mat3 => M 0 2) hB
    have h11 := congrArg (fun M : Mat3 => M 1 1) hB
    have h12 := congrArg (fun M : Mat3 => M 1 2) hB
    have b01 : B 0 1 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_three, h₀, h₁, h₂] using h01
    have b02 : B 0 2 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_three, h₀, h₁, h₂] using h02
    have hnorm : B 1 1 ^ 2 + B 2 1 ^ 2 = 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, b01] at h11
        nlinarith
    have horth : B 1 1 * B 1 2 + B 2 1 * B 2 2 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_three, b01] using h12
    have hdet : B 1 1 * B 2 2 - B 1 2 * B 2 1 = 1 := by
        simpa [Matrix.det_fin_three, h₀, h₁, h₂] using hd
    have hb : B 1 2 = - B 2 1 := by
        linear_combination B 1 1 * horth - B 2 1 * hdet - B 1 2 * hnorm
    have hc : B 2 2 = B 1 1 := by
        linear_combination B 2 1 * horth + B 1 1 * hdet - B 2 2 * hnorm
    refine ⟨B 1 1, B 2 1, hnorm, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
        norm_num [givens12, h₀, h₁, h₂, b01, b02, hb, hc]

theorem so3_givens_factor (A : Mat3) (hA : A.transpose * A = 1) (hd : A.det = 1) :
    ∃ c s p q a b : ℝ, c ^ 2 + s ^ 2 = 1 ∧ p ^ 2 + q ^ 2 = 1 ∧ a ^ 2 + b ^ 2 = 1 ∧
        A = givens01 c s * givens02 p q * givens12 a b := by
    have hcol := congrArg (fun M : Mat3 => M 0 0) hA
    have h : (A 0 0) ^ 2 + (A 1 0) ^ 2 + (A 2 0) ^ 2 = 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three] at hcol
        nlinarith
    obtain ⟨c,s,r,hcs,hrz,halign,hzero⟩ := align_unit_column (A 0 0) (A 1 0) (A 2 0) h
    let Q := givens01 c s
    let P := givens02 r (A 2 0)
    let C := Q.transpose * A
    let B := P.transpose * C
    have hQ : Q * Q.transpose = 1 := givens01_mul_transpose _ _ hcs
    have hP : P * P.transpose = 1 := givens02_mul_transpose _ _ hrz
    have dQ : Q.det = 1 := givens01_det _ _ hcs
    have dP : P.det = 1 := givens02_det _ _ hrz
    have c0 : C 0 0 = r := by
        simpa [C, Q, givens01, Matrix.mul_apply, Fin.sum_univ_three] using halign
    have c1 : C 1 0 = 0 := by
        simpa [C, Q, givens01, Matrix.mul_apply, Fin.sum_univ_three] using hzero
    have c2 : C 2 0 = A 2 0 := by
        norm_num [C, Q, givens01, Matrix.mul_apply, Fin.sum_univ_three]
    have b0 : B 0 0 = 1 := by
        simp [B, P, givens02, Matrix.mul_apply, Fin.sum_univ_three, c0, c2]
        nlinarith
    have b1 : B 1 0 = 0 := by
        norm_num [B, P, givens02, Matrix.mul_apply, Fin.sum_univ_three, c1]
    have b2 : B 2 0 = 0 := by
        simp [B, P, givens02, Matrix.mul_apply, Fin.sum_univ_three, c0, c2]
        ring
    have hC : C.transpose * C = 1 := by
        dsimp only [C]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
            ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, hA]
    have hB : B.transpose * B = 1 := by
        dsimp only [B]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
            ← Matrix.mul_assoc P, hP, Matrix.one_mul, hC]
    have dB : B.det = 1 := by
        simp only [B, C, Matrix.det_mul, Matrix.det_transpose, dQ, dP, hd, mul_one]
    obtain ⟨a,b,hab,hBform⟩ := residual_matrix_is_givens12 B hB dB b0 b1 b2
    refine ⟨c,s,r,A 2 0,a,b,hcs,hrz,hab,?_⟩
    change A = Q * P * givens12 a b
    rw [← hBform]
    dsimp only [B, C]
    rw [Matrix.mul_assoc Q P, ← Matrix.mul_assoc P, hP, Matrix.one_mul,
        ← Matrix.mul_assoc, hQ, Matrix.one_mul]

theorem so3_angle_factor (A : Mat3) (hA : A.transpose * A = 1) (hd : A.det = 1) :
    ∃ t u v : ℝ, A = givens01 (Real.cos t) (Real.sin t) *
        givens02 (Real.cos u) (Real.sin u) * givens12 (Real.cos v) (Real.sin v) := by
    obtain ⟨c,s,p,q,a,b,hcs,hpq,hab,he⟩ := so3_givens_factor A hA hd
    obtain ⟨t,ht,ht'⟩ := unit_pair_is_cos_sin c s hcs
    obtain ⟨u,hu,hu'⟩ := unit_pair_is_cos_sin p q hpq
    obtain ⟨v,hv,hv'⟩ := unit_pair_is_cos_sin a b hab
    exact ⟨t,u,v,by rw [ht,ht',hu,hu',hv,hv',← he]⟩

end CNNAComparison.PrimitiveClosure
