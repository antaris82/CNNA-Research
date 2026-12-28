import NativeMixBinding
import RationalTargetLift
import AdjacentEvenQuarter

open CSR CRing TField TOField
namespace LocalStar.Rootless.NativeMixScalar
open NativeMixEntry AdjacentEvenQuarter
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => RationalQuarterCrossing.gap
local notation "c" => NativeMixOrbit.cosine

theorem width_bounds (b : TreeN) :
    𝟘 < invWidth b ∧ 𝟘 < rho b ∧ rho b ≤ 𝟙 := by
    have hu : 𝟘 < invWidth b := r249C_iP_pos b
    have hh : invWidth b ≤ r242HalfQ := r249C_iP_le_half b
    have hr : r242HalfQ < (𝟙 : Q) := by decide +kernel
    have hp := RationalQuarterCrossing.gap_pos (invWidth b) (TOField.lt_of_le_of_lt hh hr)
    have h := TOField.add_le_add_left (𝟙 : Q) (TOField.neg_le_neg (TOField.le_of_lt hu))
    rw [neg_zero,add_zero] at h
    exact ⟨hu,hp,h⟩

theorem signed_magnitudes (b : TreeN) :
    𝟘 < -siblingBeta b ∧ -siblingBeta b ≤ twice (invWidth b) ∧
    𝟘 < childBeta b ∧ childBeta b ≤ twice (invWidth b) := by
    obtain ⟨hu,hp,hr⟩ := width_bounds b
    have h1 := TOField.mul_pos hp hu
    have h2 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt hu) hr
    rw [one_mul] at h2
    have h3 := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hp) hr
    rw [mul_one] at h3
    have h4 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt hu) (TOField.le_trans h3 hr)
    rw [one_mul] at h4
    have h5 := TOField.mul_pos (TOField.mul_pos hp hp) hu
    unfold siblingBeta childBeta twice
    rw [neg_add, mul_neg,neg_neg]
    constructor
    · have h := TOField.add_lt_add_of_lt_of_le h1 (TOField.le_of_lt h1)
      rw [zero_add] at h
      exact h
    · refine ⟨TOField.add_le_add h2 h2,?_,TOField.add_le_add h4 h4⟩
      have h := TOField.add_lt_add_of_lt_of_le h5 (TOField.le_of_lt h5)
      rw [zero_add] at h
      exact h

theorem square_bounds (b : TreeN) :
    𝟘 < siblingBeta b*siblingBeta b ∧
    siblingBeta b*siblingBeta b ≤ twice (invWidth b)*twice (invWidth b) ∧
    𝟘 < childBeta b*childBeta b ∧
    childBeta b*childBeta b ≤ twice (invWidth b)*twice (invWidth b) := by
    obtain ⟨hs,ht,hc,hd⟩ := signed_magnitudes b
    have h1 := TOField.mul_pos hs hs
    have h2 := TOField.mul_le_mul (TOField.le_of_lt hs) ht (TOField.le_of_lt hs) ht
    rw [neg_mul_neg] at h1 h2
    exact ⟨h1,h2,TOField.mul_pos hc hc,TOField.mul_le_mul (TOField.le_of_lt hc) hd (TOField.le_of_lt hc) hd⟩

theorem cosine_eq (beta : Q) : c beta = doubleCos (beta*beta) := by
    unfold NativeMixOrbit.cosine NativeMixOrbit.cosine0
    rw [cosine_formula]
    unfold twice
    simp only [right_distrib,one_mul]

theorem cosine_bounds (beta : Q) (hb : 𝟘 < beta*beta) (h1 : beta*beta < 𝟙)
    (h8 : eight (beta*beta) ≤ 𝟙) :
    𝟘 ≤ c beta ∧ c beta < 𝟙 ∧ R (c beta) ≤ eight (beta*beta) := by
    rw [cosine_eq]
    have h := double_bounds (beta*beta) hb h1 h8
    refine ⟨h.1,h.2.1,?_⟩
    unfold RationalQuarterCrossing.gap doubleCos smallGap
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    have h0 := TOField.add_le_add_left (𝟙 : Q) (TOField.neg_le_neg (TOField.le_of_lt hb))
    rw [neg_zero,add_zero] at h0
    have two_nonneg (x : Q) (hx : 𝟘 ≤ x) : 𝟘 ≤ twice x := by
      have hh := TOField.add_le_add hx hx
      rw [zero_add] at hh
      exact hh
    have hpos : 𝟘 ≤ eight (beta*beta) :=
      two_nonneg _ (two_nonneg _ (two_nonneg _ (TOField.le_of_lt hb)))
    have hh := TOField.mul_le_mul_of_nonneg_left hpos h0
    rw [mul_one] at hh
    exact hh

end LocalStar.Rootless.NativeMixScalar
