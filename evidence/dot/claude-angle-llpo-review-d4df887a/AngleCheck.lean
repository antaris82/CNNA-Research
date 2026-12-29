import AngleDyadic

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget
open CNNA.D2AnglePair CNNA.D2AngleGlobal

namespace CNNA.D2AngleCheck

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "o" => TreeN.zero

/-- Every signed endpoint has a uniform pair of turns of least cost. -/
def UniformPairAttained : Prop := ∀ z : C, G z → ∃ w : C, G w ∧ M w w = z ∧
    ∀ a b : C, G a → G b → M a b = z → chord w+chord w ≤ chord a+chord b

theorem neg_unit (w : C) (hw : G w) : G (cneg w) := by
    change (-w.1)*(-w.1)+(-w.2)*(-w.2) = 𝟙
    rw [neg_mul_neg,neg_mul_neg]
    exact hw

theorem neg_square (w : C) : M (cneg w) (cneg w) = M w w := by
    apply Prod.ext
    · change (-w.1)*(-w.1) + -((-w.2)*(-w.2)) = w.1*w.1 + -(w.2*w.2)
      rw [neg_mul_neg,neg_mul_neg]
    · change (-w.2)*(-w.1) + (-w.1)*(-w.2) = w.2*w.1+w.1*w.2
      rw [neg_mul_neg,neg_mul_neg]

/-- Comparison with the opposite root forces a nonnegative real part. -/
theorem re_nonneg_of_min (w : C) (hw : G w)
        (h : chord w+chord w ≤ chord (cneg w)+chord (cneg w)) : 𝟘 ≤ w.1 := by
    apply TreeR.le_of_not_lt
    intro hn
    rw [chord_linear w hw,chord_linear _ (neg_unit w hw)] at h
    change ((𝟙+𝟙) + -((𝟙+𝟙)*w.1))+((𝟙+𝟙) + -((𝟙+𝟙)*w.1)) ≤
      ((𝟙+𝟙) + -((𝟙+𝟙)*(-w.1)))+((𝟙+𝟙) + -((𝟙+𝟙)*(-w.1))) at h
    have ht : (𝟘:F) < 𝟙+𝟙 := c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) TreeR.zero_lt_one
    have hm := TreeR.mul_lt_mul_of_pos_left ht hn
    rw [mul_zero] at hm
    have h₁ : (𝟙+𝟙)+(𝟙+𝟙)*w.1 < (𝟙+𝟙:F) := by
      have hh := TreeR.add_lt_add_right (𝟙+𝟙) hm
      rwa [zero_add,add_comm] at hh
    have h₂ : (𝟙+𝟙:F) < (𝟙+𝟙) + -((𝟙+𝟙)*w.1) := by
      have hh := TreeR.add_lt_add_right (-((𝟙+𝟙)*w.1)) h₁
      rwa [add_assoc,add_neg_cancel,add_zero] at hh
    have h₃ := TreeR.lt_trans h₁ h₂
    rw [mul_neg,neg_neg] at h
    have h₄ := TreeR.lt_trans (TreeR.add_lt_add_right ((𝟙+𝟙)+(𝟙+𝟙)*w.1) h₃)
      (by have hh := TreeR.add_lt_add_right ((𝟙+𝟙) + -((𝟙+𝟙)*w.1)) h₃
          rwa [add_comm ((𝟙+𝟙)+(𝟙+𝟙)*w.1)] at hh)
    exact TreeR.not_lt_of_le h h₄

/-- Uniform attainment for every undirected endpoint already at two steps is pair LLPO. -/
theorem attained_iff_pair_llpo : UniformPairAttained ↔ TreeR.CL43PairLLPO := by
    constructor
    · intro H
      apply principal_iff_pair_llpo.mp
      intro z hz
      obtain ⟨w,hw,he,hm⟩ := H z hz
      exact ⟨w,hw,he,re_nonneg_of_min w hw
        (hm _ _ (neg_unit w hw) (neg_unit w hw) ((neg_square w).trans he))⟩
    · intro H z hz
      obtain ⟨w,hw,he,hr⟩ := principal_iff_pair_llpo.mpr H z hz
      exact ⟨w,hw,he,fun a b ha hb hab => pair_min w a b hw ha hb (hab.trans he.symm) hr⟩

end CNNA.D2AngleCheck
