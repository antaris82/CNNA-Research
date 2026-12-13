module

public import LocalStar.Operators

@[expose] public section

/-!
# The center-eliminated response `P_A = I_A − (1/k) J_A`

For a selection `A` of retained children with cardinal `k = card b A` (an intrinsic count mapped
into `QStar`), `respP A` has entries `a_i a_j (δ_ij − k⁻¹)` on the retained children and zero
rows/columns elsewhere (the center row/column included).  For nonempty `A` the count is nonzero
(`card_ne_zero`) and `k · k⁻¹ = 1` is the intrinsic field inverse.

Proved here: symmetry, zero row sums, the explicit action `a_i (f_i − μ_A f)`, positive
semidefiniteness, the exact constant kernel **on the retained boundary `A`**, positive
definiteness after fixing a retained ground, the exact range, the effective complete-graph
conductance `1/k` between distinct retained children, and that singleton selections give `0`.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-- The center-eliminated normal form (entries). -/
def respP (A : Child b → Bool) : Op b
  | LV.leaf i, LV.leaf j => ind (A i) * ind (A j) * (delta j 𝟙 i + -inv (card b A))
  | LV.center, _ => 𝟘
  | LV.leaf _, LV.center => 𝟘

/-- The average of `f` over the retained children. -/
def meanA (A : Child b → Bool) (f : LV b → QStar) : QStar :=
  inv (card b A) * sumC b (fun j => ind (A j) * f (LV.leaf j))

theorem respP_leaf_leaf (A : Child b → Bool) (i j : Child b) :
    respP A (LV.leaf i) (LV.leaf j) = ind (A i) * ind (A j) * (delta j 𝟙 i + -inv (card b A)) := rfl

theorem respP_symm (A : Child b → Bool) : IsSymm (respP A) := by
  intro u w
  cases u with
  | center => cases w <;> rfl
  | leaf i =>
    cases w with
    | center => rfl
    | leaf j =>
      show ind (A i) * ind (A j) * (delta j 𝟙 i + -inv (card b A)) =
        ind (A j) * ind (A i) * (delta i 𝟙 j + -inv (card b A))
      rw [mul_comm (ind (A i)), delta_comm]

theorem act_respP_center (A : Child b → Bool) (f : LV b → QStar) :
    act (respP A) f LV.center = 𝟘 :=
  sumV_eq_zero fun _ => zero_mul _

theorem act_respP_leaf (A : Child b → Bool) (f : LV b → QStar) (i : Child b) :
    act (respP A) f (LV.leaf i) = ind (A i) * (f (LV.leaf i) + -meanA A f) := by
  show 𝟘 * f LV.center + sumC b (fun j => ind (A i) * ind (A j) *
    (delta j 𝟙 i + -inv (card b A)) * f (LV.leaf j)) = _
  have e : ∀ j, ind (A i) * ind (A j) * (delta j 𝟙 i + -inv (card b A)) * f (LV.leaf j) =
      ind (A i) * (delta j 𝟙 i * (ind (A j) * f (LV.leaf j)) +
        -(inv (card b A) * (ind (A j) * f (LV.leaf j)))) := fun j => by
    rw [mul_assoc (ind (A i)), mul_assoc (ind (A i)),
      mul_comm (ind (A j)) (delta j 𝟙 i + -inv (card b A)), mul_assoc, sub_mul]
  rw [zero_mul, zero_add, sumC_congr e, sumC_mul_left, sumC_sub,
    sumC_delta_mul' i (fun j => ind (A j) * f (LV.leaf j)), sumC_mul_left]
  unfold meanA
  cases A i with
  | false => rw [ind_false, zero_mul, zero_mul]
  | true => rw [ind_true, one_mul, one_mul, one_mul]

/-- For nonempty `A`, the deviations from the retained mean sum to zero. -/
theorem sum_dev_zero (A : Child b → Bool) (hA : ∃ i, A i = true) (f : LV b → QStar) :
    sumC b (fun i => ind (A i) * (f (LV.leaf i) + -meanA A f)) = 𝟘 := by
  obtain ⟨i0, hi0⟩ := hA
  have hk := card_ne_zero (K := QStar) hi0
  rw [sumC_congr (fun i => mul_sub (ind (A i)) (f (LV.leaf i)) (meanA A f)), sumC_sub,
    sumC_mul_right, ← card_eq_sum (K := QStar) b A]
  unfold meanA
  rw [← mul_assoc, mul_inv_self hk, one_mul, add_neg_cancel]

theorem act_respP_empty (A : Child b → Bool) (hA : ∀ i, A i = false) (f : LV b → QStar)
    (u : LV b) : act (respP A) f u = 𝟘 := by
  cases u with
  | center => exact act_respP_center A f
  | leaf i => rw [act_respP_leaf, hA i, ind_false, zero_mul]

/-- The quadratic form: `⟨f, P_A f⟩ = Σ_{i∈A} (f_i − μ_A f)²`. -/
theorem quad_respP (A : Child b → Bool) (f : LV b → QStar) :
    pair f (act (respP A) f) =
      sumC b (fun i => ind (A i) * ((f (LV.leaf i) + -meanA A f) * (f (LV.leaf i) + -meanA A f))) := by
  show f LV.center * act (respP A) f LV.center +
    sumC b (fun i => f (LV.leaf i) * act (respP A) f (LV.leaf i)) = _
  have hl : ∀ i, f (LV.leaf i) * act (respP A) f (LV.leaf i) =
      f (LV.leaf i) * (ind (A i) * (f (LV.leaf i) + -meanA A f)) := fun i => by
    rw [act_respP_leaf]
  rw [act_respP_center, mul_zero, zero_add, sumC_congr hl]
  have e : ∀ i, ind (K := QStar) (A i) * ((f (LV.leaf i) + -meanA A f) * (f (LV.leaf i) + -meanA A f)) =
      f (LV.leaf i) * (ind (A i) * (f (LV.leaf i) + -meanA A f)) +
        -(meanA A f * (ind (A i) * (f (LV.leaf i) + -meanA A f))) := fun i => by
    rw [← sub_mul, mul_left_comm]
  rw [sumC_congr e, sumC_sub, sumC_mul_left]
  cases h : anyC b A with
  | true =>
    rw [sum_dev_zero A ((anyC_true_iff b A).mp h), mul_zero, sub_zero']
  | false =>
    have hA := (anyC_false_iff b A).mp h
    have hz : ∀ i, ind (K := QStar) (A i) * (f (LV.leaf i) + -meanA A f) = 𝟘 := fun i => by
      rw [hA i, ind_false, zero_mul]
    rw [sumC_eq_zero hz, mul_zero, sub_zero']

/-- **Positive semidefiniteness** of `P_A`. -/
theorem respP_psd (A : Child b → Bool) (f : LV b → QStar) : 𝟘 ≤ pair f (act (respP A) f) := by
  rw [quad_respP]
  exact sumC_nonneg b _ (fun j => mul_nonneg (ind_nonneg _) (mul_self_nonneg _))

theorem meanA_const (A : Child b → Bool) {i0 : Child b} (hi0 : A i0 = true) (f : LV b → QStar)
    (hf : ∀ j, A j = true → f (LV.leaf j) = f (LV.leaf i0)) : meanA A f = f (LV.leaf i0) := by
  unfold meanA
  have e : ∀ j, ind (K := QStar) (A j) * f (LV.leaf j) = ind (A j) * f (LV.leaf i0) := fun j => by
    cases hj : A j with
    | false => rw [ind_false, zero_mul, zero_mul]
    | true => rw [hf j hj]
  rw [sumC_congr e, sumC_mul_right, ← card_eq_sum (K := QStar) b A, ← mul_assoc,
    inv_mul_self (card_ne_zero hi0), one_mul]

/-- **Exact constant kernel on the retained boundary `A`**: `P_A f = 0` iff `f` is constant on
the retained children (the center and absent leaves are unconstrained). -/
theorem respP_kernel (A : Child b → Bool) (f : LV b → QStar) :
    (∀ u, act (respP A) f u = 𝟘) ↔
      ∀ i j, A i = true → A j = true → f (LV.leaf i) = f (LV.leaf j) := by
  constructor
  · intro h i j hi hj
    have h1 := h (LV.leaf i)
    have h2 := h (LV.leaf j)
    rw [act_respP_leaf, hi, ind_true, one_mul] at h1
    rw [act_respP_leaf, hj, ind_true, one_mul] at h2
    rw [(sub_eq_zero_iff _ _).mp h1, (sub_eq_zero_iff _ _).mp h2]
  · intro h u
    cases u with
    | center => exact act_respP_center A f
    | leaf i =>
      rw [act_respP_leaf]
      cases hi : A i with
      | false => rw [ind_false, zero_mul]
      | true =>
        rw [meanA_const A hi f (fun j hj => h j i hj hi), add_neg_cancel, mul_zero]

/-- **Positive definiteness after fixing a retained ground** `g ∈ A`. -/
theorem respP_grounded_pos (A : Child b → Bool) (f : LV b → QStar) {g : Child b}
    (hgA : A g = true) (hg : f (LV.leaf g) = 𝟘) (hne : ∃ i, A i = true ∧ f (LV.leaf i) ≠ 𝟘) :
    𝟘 < pair f (act (respP A) f) := by
  obtain ⟨i, hi, hf⟩ := hne
  rw [quad_respP]
  have hnn : ∀ j, 𝟘 ≤ ind (K := QStar) (A j) *
      ((f (LV.leaf j) + -meanA A f) * (f (LV.leaf j) + -meanA A f)) :=
    fun j => mul_nonneg (ind_nonneg _) (mul_self_nonneg _)
  match decEqK (meanA A f) 𝟘 with
  | isTrue hm =>
    apply sumC_pos hnn i
    rw [hi, ind_true, one_mul, hm, sub_zero']
    exact fun e => hf (eq_zero_of_mul_self_eq_zero e)
  | isFalse hm =>
    apply sumC_pos hnn g
    rw [hgA, ind_true, one_mul, hg, zero_sub']
    intro e
    apply hm
    have e2 := eq_zero_of_mul_self_eq_zero e
    rw [← neg_neg (meanA A f), e2, neg_zero]

/-- **Exact range** of `P_A`: potentials supported on `A` with zero total; `P_A` is the identity
there. -/
theorem respP_range (A : Child b → Bool) (g : LV b → QStar) :
    (∃ f, ∀ u, act (respP A) f u = g u) ↔
      g LV.center = 𝟘 ∧ (∀ i, A i = false → g (LV.leaf i) = 𝟘) ∧ sumV b g = 𝟘 := by
  constructor
  · intro ⟨f, hf⟩
    have hc : g LV.center = 𝟘 := by rw [← hf]; exact act_respP_center A f
    refine ⟨hc, fun i hi => ?_, ?_⟩
    · rw [← hf, act_respP_leaf, hi, ind_false, zero_mul]
    · rw [sumV_eq, hc, zero_add, ← sumC_congr (fun i => hf (LV.leaf i)),
        sumC_congr (fun i => act_respP_leaf A f i)]
      cases h : anyC b A with
      | true => exact sum_dev_zero A ((anyC_true_iff b A).mp h) f
      | false =>
        have hA := (anyC_false_iff b A).mp h
        exact sumC_eq_zero fun i => by rw [hA i, ind_false, zero_mul]
  · intro ⟨hc, hs, hz⟩
    refine ⟨g, fun u => ?_⟩
    have hsum : sumC b (fun j => ind (K := QStar) (A j) * g (LV.leaf j)) = 𝟘 := by
      have e : ∀ j, ind (K := QStar) (A j) * g (LV.leaf j) = g (LV.leaf j) := fun j => by
        cases hj : A j with
        | false => rw [hs j hj, ind_false, zero_mul]
        | true => rw [ind_true, one_mul]
      rw [sumC_congr e]
      rw [sumV_eq, hc, zero_add] at hz
      exact hz
    cases u with
    | center => rw [act_respP_center, hc]
    | leaf i =>
      rw [act_respP_leaf]
      unfold meanA
      rw [hsum, mul_zero, sub_zero']
      cases hi : A i with
      | false => rw [hs i hi, ind_false, zero_mul]
      | true => rw [ind_true, one_mul]

/-- Zero row sums. -/
theorem respP_row_sum (A : Child b → Bool) (u : LV b) : sumV b (fun w => respP A u w) = 𝟘 := by
  have e : sumV b (fun w => respP A u w) = act (respP A) (fun _ => 𝟙) u :=
    sumV_congr fun w => (mul_one _).symm
  rw [e]
  cases u with
  | center => exact act_respP_center A _
  | leaf i =>
    rw [act_respP_leaf]
    cases hi : A i with
    | false => rw [ind_false, zero_mul]
    | true => rw [meanA_const A hi _ (fun _ _ => rfl), add_neg_cancel, mul_zero]

/-- Zero-extension: the center row and rows of absent ports vanish (trivially). -/
theorem respP_absent_row (A : Child b → Bool) (u : LV b)
    (hu : u = LV.center ∨ ∃ i, u = LV.leaf i ∧ A i = false) (w : LV b) : respP A u w = 𝟘 := by
  cases hu with
  | inl h => rw [h]; rfl
  | inr h =>
    obtain ⟨i, hi, hA⟩ := h
    rw [hi]
    cases w with
    | center => rfl
    | leaf j =>
      rw [respP_leaf_leaf, hA, ind_false, zero_mul, zero_mul]

/-- **Effective complete-graph conductance**: between distinct retained children the off-diagonal
entry is `−1/k`, i.e. an induced edge of conductance `1/k`. -/
theorem respP_offdiag (A : Child b → Bool) {i j : Child b} (hi : A i = true) (hj : A j = true)
    (hij : i ≠ j) : respP A (LV.leaf i) (LV.leaf j) = -inv (card b A) := by
  rw [respP_leaf_leaf, hi, hj, ind_true, one_mul, one_mul, delta_ne _ hij, zero_sub']

/-- Diagonal entries on retained children: `1 − 1/k`. -/
theorem respP_diag (A : Child b → Bool) {i : Child b} (hi : A i = true) :
    respP A (LV.leaf i) (LV.leaf i) = 𝟙 + -inv (card b A) := by
  rw [respP_leaf_leaf, hi, ind_true, one_mul, one_mul, delta_self]

/-- A selection with exactly one retained child gives the zero operator. -/
theorem respP_singleton (A : Child b → Bool) (hA : cnt b A = TreeN.one) : IsZeroOp (respP A) := by
  have hk : card (K := QStar) b A = 𝟙 := by
    unfold card
    rw [hA]
    exact natCast_one
  intro u w
  cases u with
  | center => rfl
  | leaf i =>
    cases w with
    | center => rfl
    | leaf j =>
      rw [respP_leaf_leaf, hk, inv_one]
      cases hi : A i with
      | false => rw [ind_false, zero_mul, zero_mul]
      | true =>
        cases hj : A j with
        | false => rw [ind_false, mul_zero, zero_mul]
        | true =>
          match Child.decEq i j with
          | isTrue e => rw [e, delta_self, add_neg_cancel, mul_zero]
          | isFalse ne =>
            exfalso
            have h2 : cnt b A = TreeN.one := hA
            exact singleton_two A hi hj ne h2
where
  singleton_two (A : Child b → Bool) {i j : Child b} (hi : A i = true) (hj : A j = true)
      (ne : i ≠ j) (h : cnt b A = TreeN.one) : False := by
    have hs := sumC_ind (K := QStar) b A
    rw [h, natCast_one] at hs
    have e1 := sumC_delta (K := QStar) b i 𝟙
    have e2 := sumC_delta (K := QStar) b j 𝟙
    have hle : ∀ l, delta i 𝟙 l + delta j 𝟙 l ≤ ind (K := QStar) (A l) := fun l => by
      match Child.decEq l i, Child.decEq l j with
      | isTrue a, isTrue c => exact absurd (a.symm.trans c) ne
      | isTrue a, isFalse c =>
        rw [delta_eq _ a, delta_ne _ c, add_zero, a, hi]
        exact TOField.le_refl _
      | isFalse a, isTrue c =>
        rw [delta_ne _ a, delta_eq _ c, zero_add, c, hj]
        exact TOField.le_refl _
      | isFalse a, isFalse c =>
        rw [delta_ne _ a, delta_ne _ c, add_zero]
        exact ind_nonneg _
    have hsum : sumC b (fun l => delta i 𝟙 l + delta j 𝟙 l) ≤ sumC b (fun l => ind (K := QStar) (A l)) :=
      sumC_le b hle
    rw [sumC_add, e1, e2, hs] at hsum
    have h3 : (𝟙 : QStar) + 𝟙 ≤ 𝟙 + 𝟘 := by rw [add_zero]; exact hsum
    have h4 := le_of_add_le_add_left h3
    exact zero_lt_one h4

end LocalStar
end
