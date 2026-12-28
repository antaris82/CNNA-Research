import PrimitiveStrongClosure

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixQuadrants
open PrimitiveStrongClosure
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "U" => r163EdgeUnit
local notation "R" => r174AmbientRotation
local notation "C" => r173RotationCoord

def FirstQuadrant (p : N) (e f : Edge) : Prop :=
    ∀ q : QStar, ∀ y : F, 𝟘 ≤ q → q ≤ 𝟙 → 𝟘 ≤ y →
      ofQ q*ofQ q+y*y=𝟙 → Approx p (R p (U p e) (U p f) (ofQ q,y))

theorem sibling_first (p v : N) (i j : TreeN) (hne : i ≠ j) : FirstQuadrant p (v,j) (v,i) :=
    fun q y hq hq1 hy hu L k => NativeMixFull.sibling_full p v i j k hne q y hq hq1 hy hu L

theorem child_first (p v : N) (j i : TreeN) : FirstQuadrant p (v,j) (omegaStep TreeN.zero v j,i) :=
    fun q y hq hq1 hy hu L k => NativeMixFull.child_full p v j i k q y hq hq1 hy hu L

theorem signed_first (p : N) (e f : Edge) (hne : e ≠ f) (h : FirstQuadrant p e f) (q : QStar) (y : F)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hy : 𝟘 ≤ y ∨ y ≤ 𝟘) (hu : ofQ q*ofQ q+y*y=𝟙) :
    Approx p (R p (U p e) (U p f) (ofQ q,y)) := by
    rcases hy with hpos | hneg
    · exact h q y hq hq1 hpos hu
    · have hpos := TreeR.neg_le_neg hneg
      rw [neg_zero] at hpos
      have hu' : ofQ q*ofQ q+(-y)*(-y)=𝟙 := by rw [neg_mul,mul_neg,neg_neg]; exact hu
      have hA := h q (-y) hq hq1 hpos hu'
      have hi := rotation_inv p e f hne (ofQ q,-y) hu' hA
      unfold r173RotationInv at hi
      change Approx p (R p (U p e) (U p f) (ofQ q,-(-y))) at hi
      rw [neg_neg] at hi
      exact hi

theorem signed (p : N) (e f : Edge) (hne : e ≠ f) (h : FirstQuadrant p e f) (q : QStar) (y : F)
    (hq1 : q ≤ 𝟙) (hq0 : -𝟙 ≤ q) (hy : 𝟘 ≤ y ∨ y ≤ 𝟘) (hu : ofQ q*ofQ q+y*y=𝟙) :
    Approx p (R p (U p e) (U p f) (ofQ q,y)) := by
    rcases TOField.le_or_lt 𝟘 q with hpos | hneg
    · exact signed_first p e f hne h q y hpos hq1 hy hu
    · have hpos' := TOField.neg_le_neg (TOField.le_of_lt hneg)
      rw [neg_zero] at hpos'
      have h1 := TOField.neg_le_neg hq0
      rw [neg_neg] at h1
      have hy' : 𝟘 ≤ -y ∨ -y ≤ 𝟘 := by
        rcases hy with h1 | h2
        · exact Or.inr (by have ht := TreeR.neg_le_neg h1; rw [neg_zero] at ht; exact ht)
        · exact Or.inl (by have ht := TreeR.neg_le_neg h2; rw [neg_zero] at ht; exact ht)
      have hu' : ofQ (-q)*ofQ (-q)+(-y)*(-y)=𝟙 := by
        rw [ofQ_neg,neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
        exact hu
      have hA := signed_first p e f hne h (-q) (-y) hpos' h1 hy' hu'
      have hB := rotation_comp p e f hne (-𝟙,𝟘) (ofQ (-q),-y) (pi p e f hne) hA
      have hh : r173RotationMul (-𝟙,𝟘) (ofQ (-q),-y) = (ofQ q,y) := by
        apply Prod.ext
        · change (-𝟙 : F)*ofQ (-q) + -(𝟘*(-y)) = ofQ q
          rw [ofQ_neg,neg_mul,mul_neg,neg_neg,one_mul,zero_mul,neg_zero,add_zero]
        · change (𝟘 : F)*ofQ (-q)+(-𝟙)*(-y) = y
          rw [zero_mul,neg_mul,mul_neg,neg_neg,one_mul,zero_add]
      rw [hh] at hB
      exact hB

theorem rational (p : N) (e f : Edge) (hne : e ≠ f) (h : FirstQuadrant p e f) (q y : QStar)
    (hu : q*q+y*y=𝟙) : Approx p (R p (U p e) (U p f) (ofQ q,ofQ y)) := by
    have hq : q*q ≤ 𝟙 := by
      have hh := TOField.add_le_add_left (q*q) (LocalStar.mul_self_nonneg y)
      rw [add_zero,hu] at hh
      exact hh
    have hq1 : q ≤ 𝟙 := by
      apply TOField.le_of_not_lt
      intro hh
      have hp := TOField.lt_trans TOField.zero_lt_one hh
      have h1 := TOField.mul_lt_mul_of_pos_left hp hh
      rw [mul_one] at h1
      exact TOField.not_lt_of_le hq (TOField.lt_trans hh h1)
    have hq0 : -𝟙 ≤ q := by
      apply TOField.le_of_not_lt
      intro hh
      have h1 := TOField.neg_lt_neg hh
      rw [neg_neg] at h1
      have hp := TOField.lt_trans TOField.zero_lt_one h1
      have h2 := TOField.mul_lt_mul_of_pos_left hp h1
      rw [mul_one,neg_mul_neg] at h2
      exact TOField.not_lt_of_le hq (TOField.lt_trans h1 h2)
    have hy : (𝟘 : F) ≤ ofQ y ∨ ofQ y ≤ 𝟘 := by
      rcases TOField.le_or_lt 𝟘 y with h1 | h2
      · exact Or.inl (ofQ_le_ofQ h1)
      · exact Or.inr (ofQ_le_ofQ (TOField.le_of_lt h2))
    have hu' : ofQ q*ofQ q+ofQ y*ofQ y=𝟙 := by rw [← ofQ_mul,← ofQ_mul,← ofQ_add,hu,ofQ_one]
    exact signed p e f hne h q (ofQ y) hq1 hq0 hy hu'

end LocalStar.Rootless.NativeMixQuadrants
