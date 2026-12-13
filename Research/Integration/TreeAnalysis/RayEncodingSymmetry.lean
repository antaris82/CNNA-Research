module

public import TreeAnalysis.PrimitiveDataScope

@[expose] public section

open CSR CRing TField TOField TreeR TreeN

namespace Ray

variable {α K : Type} [DecidableEq α] [TOField K]

private theorem r200Digit_zero (T : TwoLetters α) (x : α) (h : x ≠ T.l1) :
    @digit α K _ T _ x = 𝟘 := pickD_neg h _

private theorem r200Digit_one (T : TwoLetters α) (x : α) (h : x = T.l1) :
    @digit α K _ T _ x = 𝟙 := pickD_pos h _

theorem r200Encode_eq_of_digits (T U : TwoLetters α) (r s : Ray α)
    (h : ∀ n, @digit α K _ T _ (r n) = @digit α K _ U _ (s n)) :
    @encode α K _ T _ r = @encode α K _ U _ s := by
  apply mkR_sound
  apply seqEquiv_of_eq
  intro n
  change @psum α K _ T _ r n = @psum α K _ U _ s n
  induction n with
  | nil => rfl
  | cons c n ih =>
    change @psum α K _ T _ r n + @digit α K _ T _ (r n) * eps (succ n) =
      @psum α K _ U _ s n + @digit α K _ U _ (s n) * eps (succ n)
    rw [ih,h n]

theorem r200Encode_constant_zero (T : TwoLetters α) (x : α) (h : x ≠ T.l1) :
    @encode α K _ T _ (fun _ => x) = 𝟘 := by
  have he : @encode α K _ T _ (fun _ => x) = @encode α K _ T _ (fun _ => T.l0) := by
    apply r200Encode_eq_of_digits
    intro n
    rw [r200Digit_zero T x h, r200Digit_zero T T.l0 T.ne]
  exact he.trans (@encode_all_l0 α K _ _ T)

theorem r200Encode_same_positive (T U : TwoLetters α) (h : T.l1 = U.l1) (r : Ray α) :
    @encode α K _ T _ r = @encode α K _ U _ r := by
  apply r200Encode_eq_of_digits
  intro n
  by_cases hn : r n = T.l1
  · rw [r200Digit_one T _ hn, r200Digit_one U _ (hn.trans h)]
  · rw [r200Digit_zero T _ hn, r200Digit_zero U _ (fun e => hn (e.trans h.symm))]

theorem r200Encode_same_iff_positive (T U : TwoLetters α) :
    (∀ r : Ray α, @encode α K _ T _ r = @encode α K _ U _ r) ↔ T.l1 = U.l1 := by
  constructor
  · intro h
    by_cases he : T.l1 = U.l1
    · exact he
    · have hc := h (fun _ => T.l1)
      rw [@encode_all_l1 α K _ _ T, r200Encode_constant_zero U T.l1 he] at hc
      exact (TreeR.zero_ne_one hc.symm).elim
  · intro h r
    exact r200Encode_same_positive T U h r

theorem r200Encode_rename_iff (T : TwoLetters α) (σ : α → α) (hσ : Function.Injective σ) :
    (∀ r : Ray α, @encode α K _ T _ (fun n => σ (r n)) = @encode α K _ T _ r) ↔ σ T.l1 = T.l1 := by
  constructor
  · intro h
    by_cases he : σ T.l1 = T.l1
    · exact he
    · have hc := h (fun _ => T.l1)
      rw [r200Encode_constant_zero T (σ T.l1) he, @encode_all_l1 α K _ _ T] at hc
      exact (TreeR.zero_ne_one hc).elim
  · intro h r
    apply r200Encode_eq_of_digits
    intro n
    by_cases hn : r n = T.l1
    · rw [r200Digit_one T _ ((congrArg σ hn).trans h), r200Digit_one T _ hn]
    · rw [r200Digit_zero T _ (fun e => hn (hσ (e.trans h.symm))), r200Digit_zero T _ hn]

theorem r200Encode_common_collision (T : TwoLetters α) :
    ∃ r s : Ray α, r TreeN.zero ≠ s TreeN.zero ∧
      ∀ U : TwoLetters α, @encode α K _ U _ r = @encode α K _ U _ s := by
  let r : Ray α := @rayA α T
  let s : Ray α := @rayB α T
  refine ⟨r,s,?_,?_⟩
  · change @rayA α T TreeN.zero ≠ @rayB α T TreeN.zero
    rw [@rayA_zero α T, @rayB_zero α T]
    exact T.ne
  · intro U
    by_cases h1 : U.l1 = T.l1
    · exact (r200Encode_same_positive U T h1 r).trans
        ((@encode_not_injective α K _ T _).2.trans (r200Encode_same_positive U T h1 s).symm)
    · by_cases h0 : U.l1 = T.l0
      · let V := swappedLetters T
        have hV : U.l1 = V.l1 := h0
        have he : @encode α K _ V _ r = @encode α K _ V _ s :=
          (@encode_not_injective α K _ V _).2.symm
        exact (r200Encode_same_positive U V hV r).trans
          (he.trans (r200Encode_same_positive U V hV s).symm)
      · apply r200Encode_eq_of_digits
        intro n
        cases n with
        | nil =>
          change @digit α K _ U _ (@rayA α T TreeN.zero) = @digit α K _ U _ (@rayB α T TreeN.zero)
          rw [@rayA_zero α T, @rayB_zero α T, r200Digit_zero U _ (Ne.symm h0), r200Digit_zero U _ (Ne.symm h1)]
        | cons c n =>
          cases c
          change @digit α K _ U _ (@rayA α T (succ n)) = @digit α K _ U _ (@rayB α T (succ n))
          rw [@rayA_succ α T n, @rayB_succ α T n, r200Digit_zero U _ (Ne.symm h1), r200Digit_zero U _ (Ne.symm h0)]

end Ray
end
