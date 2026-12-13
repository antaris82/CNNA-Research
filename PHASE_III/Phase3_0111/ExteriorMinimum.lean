import Phase3_0110.PastTrace

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

variable {α β : Type}

private theorem zeroWeightedSquare (s W x y : QStar) (hs : 𝟘 < s) (hW : 𝟘 < W)
    (h : s * (W * ((x + -y) * (x + -y))) = 𝟘) : x = y := by
  have hsq : (x + -y) * (x + -y) = 𝟘 := by
    match decEqK ((x + -y) * (x + -y)) 𝟘 with
    | isTrue e => exact e
    | isFalse ne => exact absurd h (mul_ne_zero' (ne_of_lt hs).symm (mul_ne_zero' (ne_of_lt hW).symm ne))
  exact (LocalStar.sub_eq_zero_iff x y).mp (eq_zero_of_mul_self_eq_zero hsq)

theorem p3di_supernode_zero_defects (L : List α) (T : List β) (E : List (β × β))
    (w a : α → QStar) (s : β → QStar) (k : β × β → QStar) (g : β → QStar)
    (hW : 𝟘 < omegaWeightedTotal L w)
    (hs : ∀ x, InL x T → 𝟘 ≤ s x) (hk : ∀ e, InL e E → 𝟘 ≤ k e)
    (h : p3dgTailEnergy L T E w a s k g =
      sumL T s * omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a)) :
    (∀ x, InL x T → s x * (omegaWeightedTotal L w *
      ((g x + -omegaWeightedCenter L w a) * (g x + -omegaWeightedCenter L w a))) = 𝟘) ∧
    (∀ e, InL e E → k e * ((g e.1 + -g e.2) * (g e.1 + -g e.2)) = 𝟘) := by
  let f := fun x => s x * (omegaWeightedTotal L w *
    ((g x + -omegaWeightedCenter L w a) * (g x + -omegaWeightedCenter L w a)))
  let j := fun e : β × β => k e * ((g e.1 + -g e.2) * (g e.1 + -g e.2))
  have hf : ∀ x, InL x T → 𝟘 ≤ f x := fun x hx =>
    mul_nonneg (hs x hx) (mul_nonneg (le_of_lt hW) (mul_self_nonneg _))
  have hj : ∀ e, InL e E → 𝟘 ≤ j e := fun e he => mul_nonneg (hk e he) (mul_self_nonneg _)
  have hd := p3dh_supernode_defect L T E w a s k g (ne_of_lt hW).symm
  let base := sumL T s * omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a)
  change p3dgTailEnergy L T E w a s k g = base + sumL T f + sumL E j at hd
  change p3dgTailEnergy L T E w a s k g = base at h
  have hz : sumL T f + sumL E j = 𝟘 := by
    apply CRing.add_left_cancel (a := base)
    rw [← add_assoc,← hd,h,add_zero]
  exact ⟨sumL_eq_zero_nonneg hf (eq_zero_of_add_eq_zero_nonneg (sumL_nonneg hf) (sumL_nonneg hj) hz),
    sumL_eq_zero_nonneg hj (eq_zero_of_add_eq_zero_nonneg' (sumL_nonneg hf) (sumL_nonneg hj) hz)⟩

theorem p3di_supernode_equalise (L : List α) (T : List β) (E : List (β × β))
    (w a : α → QStar) (s : β → QStar) (k : β × β → QStar) (g : β → QStar)
    (hW : 𝟘 < omegaWeightedTotal L w)
    (hs : ∀ x, InL x T → 𝟘 ≤ s x) (hk : ∀ e, InL e E → 𝟘 ≤ k e)
    (h : p3dgTailEnergy L T E w a s k g =
      sumL T s * omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a)) :
    (∀ x, InL x T → 𝟘 < s x → g x = omegaWeightedCenter L w a) ∧
    (∀ e, InL e E → 𝟘 < k e → g e.1 = g e.2) := by
  obtain ⟨ht,he⟩ := p3di_supernode_zero_defects L T E w a s k g hW hs hk h
  constructor
  · intro x hx hp
    exact zeroWeightedSquare (s x) (omegaWeightedTotal L w) _ _ hp hW (ht x hx)
  · intro e hm hp
    apply zeroWeightedSquare (k e) 𝟙 _ _ hp zero_lt_one
    rw [one_mul]
    exact he e hm

theorem p3di_supernode_unique_on_positive (L : List α) (T : List β) (E : List (β × β))
    (w a : α → QStar) (s : β → QStar) (k : β × β → QStar) (g : β → QStar)
    (hw : ∀ x, InL x L → 𝟘 ≤ w x) (hW : 𝟘 < omegaWeightedTotal L w)
    (hs : ∀ x, InL x T → 𝟘 < s x) (hk : ∀ e, InL e E → 𝟘 ≤ k e)
    (hmin : ∀ z : β → QStar, p3dgTailEnergy L T E w a s k g ≤ p3dgTailEnergy L T E w a s k z) :
    ∀ x, InL x T → g x = omegaWeightedCenter L w a := by
  have hs' : ∀ x, InL x T → 𝟘 ≤ s x := fun x hx => le_of_lt (hs x hx)
  have hm := p3dh_supernode_minimum L T E w a s k hw (ne_of_lt hW).symm hs' hk
  obtain ⟨z,hz⟩ := hm.1
  have hle := hmin z
  rw [hz] at hle
  have he := TOField.le_antisymm hle (hm.2 g)
  intro x hx
  exact (p3di_supernode_equalise L T E w a s k g hW hs' hk he).1 x hx (hs x hx)

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3di_supernode_zero_defects
#print axioms LocalStar.Rootless.p3di_supernode_equalise
#print axioms LocalStar.Rootless.p3di_supernode_unique_on_positive
