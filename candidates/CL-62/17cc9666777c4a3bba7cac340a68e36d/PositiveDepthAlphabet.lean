import TreeNumbers.DepthQuotient

namespace DepthQuotient

variable {α : Type}

theorem nonempty_of_count_ne_zero (x : DepthClass α) (h : count x ≠ TreeN.zero) :
    Nonempty α := by
  revert h
  induction x using ind_cls with
  | h w =>
    cases w with
    | nil =>
      intro hn
      exact False.elim (hn rfl)
    | cons a _ =>
      intro _
      exact ⟨a⟩

theorem positive_count_exists_iff_alphabet_nonempty (n : TreeN) :
    (∃ x : DepthClass α, count x = TreeN.succ n) ↔ Nonempty α := by
  constructor
  · intro ⟨x, hx⟩
    exact nonempty_of_count_ne_zero x (hx ▸ TreeN.succ_ne_zero n)
  · intro ⟨a⟩
    exact count_surjective a (TreeN.succ n)

theorem count_image_iff_zero_or_alphabet_nonempty (n : TreeN) :
    (∃ x : DepthClass α, count x = n) ↔ (n = TreeN.zero ∨ Nonempty α) := by
  constructor
  · intro ⟨x, hx⟩
    cases n with
    | nil => exact Or.inl rfl
    | cons c n =>
      cases c
      exact Or.inr ((positive_count_exists_iff_alphabet_nonempty n).mp ⟨x, hx⟩)
  · intro hr
    cases hr with
    | inl he =>
      subst n
      exact ⟨zeroD, rfl⟩
    | inr ha =>
      obtain ⟨a⟩ := ha
      exact count_surjective a n

theorem count_surjective_iff_alphabet_nonempty :
    (∀ n, ∃ x : DepthClass α, count x = n) ↔ Nonempty α := by
  constructor
  · intro h
    exact (positive_count_exists_iff_alphabet_nonempty TreeN.zero).mp (h TreeN.one)
  · intro ⟨a⟩ n
    exact count_surjective a n

end DepthQuotient
