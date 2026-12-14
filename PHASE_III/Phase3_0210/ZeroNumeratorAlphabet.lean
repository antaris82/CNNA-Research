import LocalStar.AlphabetDomains
-- CL-63 (claim bd08d5695a67498ebbba653a70653248): accepted candidate C63ZeroAlphabet.lean, body verbatim.

open CSR CRing TreeN Word TreeZ TriplePath

namespace LocalStar.Alph

variable {α : Type}

theorem c63_numer_zero_iff_depth (t : TriplePath α) :
    numer t = 𝟘 ↔ Word.depth t.p1 = Word.depth t.p2 := by
  unfold numer
  rw [pathSum_eq_depth,pathSum_eq_depth]
  exact ⟨mkZ_eq_zero,mkZ_eq_zero_of⟩

theorem c63_letters_of_zero_numer [DecidableEq α] (t : TriplePath α)
    (h : numer t = 𝟘) : ∃ a b : α, a ≠ b :=
  exists_ne_of_words t.p1 t.p2 t.ne12 ((c63_numer_zero_iff_depth t).mp h)

theorem c63_zero_at_positive_gap (a b : α) (h : a ≠ b) (D : TreeN)
    (hD : PathLT TreeN.zero D) : ∃ t : TriplePath α, numer t = 𝟘 ∧ denom t = D :=
  @universal_witness α ⟨a,b,h⟩ 𝟘 D hD

theorem c63_zero_numer_gap_iff [DecidableEq α] (D : TreeN) :
    (∃ t : TriplePath α, numer t = 𝟘 ∧ denom t = D) ↔
      PathLT TreeN.zero D ∧ (∃ a b : α, a ≠ b) := by
  constructor
  · intro h
    obtain ⟨t,hz,hd⟩ := h
    exact ⟨hd ▸ denom_pos t,c63_letters_of_zero_numer t hz⟩
  · intro h
    obtain ⟨a,b,hn⟩ := h.2
    exact c63_zero_at_positive_gap a b hn D h.1

theorem c63_zero_numer_iff_two_letters [DecidableEq α] :
    (∃ t : TriplePath α, numer t = 𝟘) ↔ ∃ a b : α, a ≠ b := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := h
    exact c63_letters_of_zero_numer t ht
  · intro h
    obtain ⟨t,hz,_⟩ := (c63_zero_numer_gap_iff TreeN.one).mpr ⟨zero_lt_succ _,h⟩
    exact ⟨t,hz⟩

theorem c63_zero_numer_iff_realization [DecidableEq α] :
    (∃ t : TriplePath α, numer t = 𝟘) ↔
      ∀ f : Frac, ∃ t : TriplePath α, Frac.Eqv (toFrac t) f :=
  c63_zero_numer_iff_two_letters.trans realization_iff_two_letters.symm

theorem c63_zero_representatives_coincide (t u : TriplePath α)
    (ht : numer t = 𝟘) (hu : numer u = 𝟘) : TreeQ.mk t = TreeQ.mk u := by
  apply TreeQ.sound
  unfold Rel
  rw [ht,hu,CSR.zero_mul,CSR.zero_mul]

theorem c63_nf_zero : RatNF.nf Frac.zero = Frac.zero := rfl

theorem c63_canon_zero_iff_numer (t : TriplePath α) :
    RatNF.canonQ (TreeQ.mk t) = Frac.zero ↔ numer t = 𝟘 := by
  rw [RatNF.canonQ_mk,← c63_nf_zero]
  constructor
  · intro h
    have e := RatNF.nf_eqv (toFrac t)
    rw [h] at e
    exact Frac.num_eq_zero_of_eqv_zero
      (Frac.eqv_trans (Frac.eqv_symm e) (RatNF.nf_eqv Frac.zero))
  · intro h
    exact RatNF.nf_sound (Frac.eqv_zero_of_num_eq_zero h)

theorem c63_zero_class_iff_two_letters [DecidableEq α] :
    (∃ q : TreeQ α, RatNF.canonQ q = Frac.zero) ↔ ∃ a b : α, a ≠ b := by
  rw [← c63_zero_numer_iff_two_letters]
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h
    revert hq
    induction q using TreeQ.ind_mk with
    | h t => exact fun ht => ⟨t,(c63_canon_zero_iff_numer t).mp ht⟩
  · intro h
    obtain ⟨t,ht⟩ := h
    exact ⟨TreeQ.mk t,(c63_canon_zero_iff_numer t).mpr ht⟩


theorem c63_no_zero_iff_all_equal [DecidableEq α] :
    (∀ t : TriplePath α, numer t ≠ 𝟘) ↔ ∀ a b : α, a = b := by
  constructor
  · intro hn a b
    by_cases h : a = b
    · exact h
    · obtain ⟨t,ht⟩ := c63_zero_at_positive_gap a b h TreeN.one (zero_lt_succ _)
      exact (hn t ht.1).elim
  · exact numer_ne_zero_of_allEqual

end LocalStar.Alph

