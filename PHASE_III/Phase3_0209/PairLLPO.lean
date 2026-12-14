import TreeAnalysis.ApartnessStrength
-- CL-43 (claim 8e990f6409d54fc9909ff61bde155aeb): accepted candidate PairLLPO.lean, body verbatim.

open CSR CRing TField TOField
namespace TreeR

def CL43Hit (p : TreeN → Bool) : Prop := ∃ i, p i = true

def CL43PairLLPO : Prop :=
  ∀ p q : TreeN → Bool, ¬ (CL43Hit p ∧ CL43Hit q) → ¬ CL43Hit p ∨ ¬ CL43Hit q

variable {K : Type} [TOField K]

theorem cl43_pair_llpo_zero_product :
    CL43PairLLPO ↔ ZeroProductDisjunction K := by
  constructor
  · intro H x y hxy
    obtain ⟨s,hs,ex⟩ := exists_regular_rep x
    obtain ⟨t,ht,ey⟩ := exists_regular_rep y
    subst x
    subst y
    have h : ¬ (CL43Hit (gapTest s) ∧ CL43Hit (gapTest t)) := by
      rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      exact ne_of_apart (apart_mul (apart_of_gap hs hi) (apart_of_gap ht hj)) hxy
    cases H (gapTest s) (gapTest t) h with
    | inl h => exact Or.inl (eq_zero_of_no_gap hs (fun i => bool_false_of_ne_true (fun hi => h ⟨i,hi⟩)))
    | inr h => exact Or.inr (eq_zero_of_no_gap ht (fun j => bool_false_of_ne_true (fun hj => h ⟨j,hj⟩)))
  · intro H p q h
    have hz : markovReal K p * markovReal K q = 𝟘 := by
      apply eq_of_not_apart
      intro ha
      exact h ⟨exists_true_of_markovReal_apart (apart_of_apart_mul_left ha),
        exists_true_of_markovReal_apart (apart_of_apart_mul_right ha)⟩
    cases H _ _ hz with
    | inl hp =>
      apply Or.inl
      rintro ⟨i,hi⟩
      rw [none_of_markovReal_eq_zero hp i] at hi
      cases hi
    | inr hq =>
      apply Or.inr
      rintro ⟨i,hi⟩
      rw [none_of_markovReal_eq_zero hq i] at hi
      cases hi

theorem cl43_product_zero_of_zero_reflection (x y l r : TreeR K)
    (hl : l = 𝟘 ↔ x = 𝟘) (hr : r = 𝟘 ↔ y = 𝟘) :
    l*r = 𝟘 ↔ x*y = 𝟘 := by
  constructor
  · intro he
    apply eq_of_not_not_eq
    intro hn
    have hx : x ≠ 𝟘 := fun h => hn (by rw [h,zero_mul])
    have hy : y ≠ 𝟘 := fun h => hn (by rw [h,mul_zero])
    exact mul_ne_zero' (fun h => hx (hl.mp h)) (fun h => hy (hr.mp h)) he
  · intro he
    apply eq_of_not_not_eq
    intro hn
    have hx : l ≠ 𝟘 := fun h => hn (by rw [h,zero_mul])
    have hy : r ≠ 𝟘 := fun h => hn (by rw [h,mul_zero])
    exact mul_ne_zero' (fun h => hx (hl.mpr h)) (fun h => hy (hr.mpr h)) he

theorem cl43_product_zero_iff_not_both_positive (l r : TreeR K)
    (hl : 𝟘 ≤ l) (hr : 𝟘 ≤ r) :
    l*r = 𝟘 ↔ ¬ (𝟘 < l ∧ 𝟘 < r) := by
  constructor
  · intro hz h
    have hp := TreeR.mul_pos h.1 h.2
    rw [hz] at hp
    exact TreeR.lt_irrefl _ hp
  · intro h
    apply eq_of_not_apart
    intro ha
    have haL := apart_of_apart_mul_left ha
    have haR := apart_of_apart_mul_right ha
    exact h ⟨haL.elim (fun hlt => (TreeR.not_lt_of_le hl hlt).elim) id,
      haR.elim (fun hlt => (TreeR.not_lt_of_le hr hlt).elim) id⟩

theorem cl43_calibrated_zero_disjunction
    (L R : TreeR K → TreeR K → TreeR K)
    (hL : ∀ x y, L x y = 𝟘 ↔ x = 𝟘) (hR : ∀ x y, R x y = 𝟘 ↔ y = 𝟘) :
    (∀ x y, L x y * R x y = 𝟘 → L x y = 𝟘 ∨ R x y = 𝟘) ↔ CL43PairLLPO := by
  rw [cl43_pair_llpo_zero_product (K := K)]
  constructor
  · intro H x y h
    exact (H x y ((cl43_product_zero_of_zero_reflection x y _ _ (hL x y) (hR x y)).mpr h)).elim
      (fun hl => Or.inl ((hL x y).mp hl)) (fun hr => Or.inr ((hR x y).mp hr))
  · intro H x y h
    exact (H x y ((cl43_product_zero_of_zero_reflection x y _ _ (hL x y) (hR x y)).mp h)).elim
      (fun hl => Or.inl ((hL x y).mpr hl)) (fun hr => Or.inr ((hR x y).mpr hr))

end TreeR
