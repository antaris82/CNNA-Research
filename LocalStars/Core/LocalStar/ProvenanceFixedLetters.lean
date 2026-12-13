module

public import LocalStar.ProvenanceTransfer

@[expose] public section

open TreeN ListOps Word TreeZ CSR CRing TriplePath

namespace LocalStar
namespace Prov

open Info NumPre NumRep RatNF WordAlg

variable {α : Type}

theorem r195Word_fixed_iff (σ : α → α) (w : Word α) :
    mapL σ w = w ↔ ∀ a, InL a w → σ a = a := by
  induction w with
  | nil => exact ⟨fun _ _ h => h.elim, fun _ => rfl⟩
  | cons a w ih =>
    constructor
    · intro h b hb
      change σ a :: mapL σ w = a :: w at h
      have hh := List.cons.inj h
      cases hb with
      | inl he => rw [he]; exact hh.1
      | inr he => exact ih.mp hh.2 b he
    · intro h
      change σ a :: mapL σ w = a :: w
      rw [h a (Or.inl rfl), ih.mpr (fun b hb => h b (Or.inr hb))]

private theorem r195Fixed_rep (σ : α → α) (a : α) (ha : σ a = a) (n : TreeN) :
    mapL σ (rep a n) = rep a n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change σ a :: mapL σ (rep a n) = a :: rep a n
    rw [ha,ih]

private theorem r195Fixed_witness (σ : α → α) (hσ : Function.Injective σ)
    [TwoLetters α] (h0 : σ (TwoLetters.l0 : α) = TwoLetters.l0)
    (h1 : σ (TwoLetters.l1 : α) = TwoLetters.l1) (p q D : TreeN) (hD : PathLT TreeN.zero D) :
    mapA σ hσ (witness p q D hD) = witness p q D hD := by
  apply triple_ext
  · change mapL σ (wP1 p D) = wP1 p D
    unfold wP1
    exact r195Fixed_rep σ _ h0 _
  · change mapL σ (wP2 q D) = wP2 q D
    unfold wP2
    exact r195Fixed_rep σ _ h1 _
  · change mapL σ (wP3 q) = wP3 q
    unfold wP3
    change σ TwoLetters.l0 :: mapL σ (rep TwoLetters.l1 (wk' q)) = TwoLetters.l0 :: rep TwoLetters.l1 (wk' q)
    rw [h0,r195Fixed_rep σ _ h1]

theorem r195Equivariant_section_of_fixed_pair (σ : α → α) (hσ : Function.Injective σ)
    (a b : α) (hne : a ≠ b) (ha : σ a = a) (hb : σ b = b) :
    ∃ s : TreeQ α → TriplePath α, (∀ x, TreeQ.mk (s x) = x) ∧ ∀ x, s x = mapA σ hσ (s x) := by
  letI : TwoLetters α := ⟨a,b,hne⟩
  refine ⟨fun x => ofFrac (canonQ x), mk_ofFrac_canonQ, ?_⟩
  intro x
  exact (r195Fixed_witness σ hσ ha hb _ _ _ _).symm

private theorem r195Different_fixed_words [DecidableEq α] (σ : α → α)
    (w z : Word α) (hlen : pathSum w = pathSum z) (hne : w ≠ z)
    (hw : ∀ a, InL a w → σ a = a) (hz : ∀ a, InL a z → σ a = a) :
    ∃ a b : α, a ≠ b ∧ σ a = a ∧ σ b = b := by
  induction w generalizing z with
  | nil =>
    cases z with
    | nil => exact (hne rfl).elim
    | cons b z =>
      rw [pathSum_cons] at hlen
      have h := (TreeN.succ_ne_zero (pathSum z)) hlen.symm
      exact h.elim
  | cons a w ih =>
    cases z with
    | nil =>
      rw [pathSum_cons] at hlen
      exact ((TreeN.succ_ne_zero (pathSum w)) hlen).elim
    | cons b z =>
      by_cases hab : a = b
      · subst b
        rw [pathSum_cons, pathSum_cons] at hlen
        exact ih z (TreeN.succ_injective hlen) (fun h => hne (congrArg (List.cons a) h))
          (fun c hc => hw c (Or.inr hc)) (fun c hc => hz c (Or.inr hc))
      · exact ⟨a,b,hab,hw a (Or.inl rfl),hz b (Or.inl rfl)⟩

theorem r195Equivariant_section_iff_fixed_pair [DecidableEq α] [TwoLetters α]
    (σ : α → α) (hσ : Function.Injective σ) :
    (∃ s : TreeQ α → TriplePath α, (∀ x, TreeQ.mk (s x) = x) ∧ ∀ x, s x = mapA σ hσ (s x)) ↔
      ∃ a b : α, a ≠ b ∧ σ a = a ∧ σ b = b := by
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := h
    let t := s (TreeQ.zeroQ : TreeQ α)
    have hm : TreeQ.mk t = TreeQ.zeroQ := hs _
    rw [TreeQ.mk_eq_ofF, TreeQ.zeroQ] at hm
    have hn : numer t = 𝟘 := Frac.num_eq_zero_of_eqv_zero (TreeQ.ofF_exact hm)
    have hl : pathSum t.p1 = pathSum t.p2 := mkZ_eq_zero hn
    have hf : mapA σ hσ t = t := (he _).symm
    exact r195Different_fixed_words σ t.p1 t.p2 hl t.ne12
      ((r195Word_fixed_iff σ t.p1).mp (congrArg TriplePath.p1 hf))
      ((r195Word_fixed_iff σ t.p2).mp (congrArg TriplePath.p2 hf))
  · intro h
    obtain ⟨a,b,hab,ha,hb⟩ := h
    exact r195Equivariant_section_of_fixed_pair σ hσ a b hab ha hb

end Prov
end LocalStar
