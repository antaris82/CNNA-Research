module

public import LocalStar.ResponseP

@[expose] public section

/-!
# C10. Exact nonvanishing criteria for local response commutators

All commutators are `comm X Y = XY − YX` on the labelled carrier `LV b` (`Op b`), with finite
sums and intrinsic `QStar` arithmetic.  The commutator of symmetric responses is skew-symmetric
(`comm_skew`, `comm_respR_respR_skew`, …).

Nonvanishing is stated in the strong form "some entry is nonzero" (`∃ u w, … ≠ 𝟘`), and
vanishing as `IsZeroOp`; both are characterized exactly.

* `R_A / R_B` (both nonempty):  nonzero iff `A ≠ B`  (`commRR_nonzero_iff`, `commRR_zero_iff`);
* `P_A / P_B`:  nonzero iff `A∩B`, `A∖B`, `B∖A` are all nonempty  (`commPP_nonzero_iff`);
* `R_A / P_B`:  nonzero iff `A∩B` and `B∖A` are nonempty  (`commRP_nonzero_iff`), and the same
  criterion for the reversed order `[P_B, R_A]` (`commPR_nonzero_iff`).

The `P` and mixed criteria need no nonemptiness hypotheses (empty and singleton selections are
covered: they never satisfy the criteria and give commuting, indeed zero, responses).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

theorem opMul_eq (X Y : Op b) (u w : LV b) :
    opMul X Y u w = X u LV.center * Y LV.center w + sumC b (fun l => X u (LV.leaf l) * Y (LV.leaf l) w) :=
  rfl

theorem comm_respR_respR_skew (A B : Child b → Bool) : IsSkew (comm (respR A) (respR B)) :=
  comm_skew (respR_symm A) (respR_symm B)

theorem comm_respP_respP_skew (A B : Child b → Bool) : IsSkew (comm (respP A) (respP B)) :=
  comm_skew (respP_symm A) (respP_symm B)

theorem comm_respR_respP_skew (A B : Child b → Bool) : IsSkew (comm (respR A) (respP B)) :=
  comm_skew (respR_symm A) (respP_symm B)

/-! ## Boolean selections -/

theorem and_true_iff' (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by
  cases x with
  | false => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | true =>
    cases y with
    | false => exact ⟨fun h => (nomatch h), fun h => (nomatch h.2)⟩
    | true => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem and_not_true_iff (x y : Bool) : (x && !y) = true ↔ x = true ∧ y = false := by
  cases x with
  | false => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | true =>
    cases y with
    | false => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | true => exact ⟨fun h => (nomatch h), fun h => (nomatch h.2)⟩

/-- Decision of `∃ i, A i = true ∧ B i = true`. -/
theorem exists_inter_or (A B : Child b → Bool) :
    (∃ i, A i = true ∧ B i = true) ∨ (∀ i, A i = true → B i = false) := by
  cases h : anyC b (fun i => A i && B i) with
  | true =>
    obtain ⟨i, hi⟩ := (anyC_true_iff b _).mp h
    exact Or.inl ⟨i, (and_true_iff' _ _).mp hi⟩
  | false =>
    refine Or.inr fun i hA => ?_
    have h2 := (anyC_false_iff b _).mp h i
    cases hB : B i with
    | false => rfl
    | true => rw [hA, hB] at h2; exact (nomatch h2)

/-- Decision of `∃ i, A i = true ∧ B i = false`. -/
theorem exists_diff_or (A B : Child b → Bool) :
    (∃ i, A i = true ∧ B i = false) ∨ (∀ i, A i = true → B i = true) := by
  cases h : anyC b (fun i => A i && !B i) with
  | true =>
    obtain ⟨i, hi⟩ := (anyC_true_iff b _).mp h
    exact Or.inl ⟨i, (and_not_true_iff _ _).mp hi⟩
  | false =>
    refine Or.inr fun i hA => ?_
    have h2 := (anyC_false_iff b _).mp h i
    cases hB : B i with
    | true => rfl
    | false => rw [hA, hB] at h2; exact (nomatch h2)

theorem bool_ne_true {x : Bool} (h : x = false) : x ≠ true := fun e => by rw [h] at e; exact (nomatch e)

theorem child_ne_of_sel {A : Child b → Bool} {i j : Child b} (hi : A i = true) (hj : A j = false) :
    i ≠ j := fun e => by rw [e, hj] at hi; exact (nomatch hi)

/-! ## `R_A / R_B` -/

theorem respR_leaf_sum_zero (A B : Child b → Bool) {i j : Child b} (hij : i ≠ j) :
    sumC b (fun l => respR A (LV.leaf i) (LV.leaf l) * respR B (LV.leaf l) (LV.leaf j)) = 𝟘 :=
  sumC_eq_zero fun l => match Child.decEq l i with
    | isTrue e => by
      show ind (A i) * delta l 𝟙 i * (ind (B l) * delta j 𝟙 l) = 𝟘
      rw [e, delta_ne _ hij, mul_zero, mul_zero]
    | isFalse ne => by
      show ind (A i) * delta l 𝟙 i * (ind (B l) * delta j 𝟙 l) = 𝟘
      rw [delta_ne _ (fun e => ne e.symm), mul_zero, zero_mul]

/-- Off-diagonal child entry of `[R_A, R_B]`: `a_i b_j − b_i a_j`. -/
theorem commRR_entry (A B : Child b → Bool) {i j : Child b} (hij : i ≠ j) :
    comm (respR A) (respR B) (LV.leaf i) (LV.leaf j) =
      ind (A i) * ind (B j) + -(ind (B i) * ind (A j)) := by
  show opMul (respR A) (respR B) (LV.leaf i) (LV.leaf j) +
    -opMul (respR B) (respR A) (LV.leaf i) (LV.leaf j) = _
  rw [opMul_eq, opMul_eq, respR_leaf_sum_zero A B hij, respR_leaf_sum_zero B A hij, add_zero,
    add_zero]
  show -ind (A i) * -ind (B j) + -(-ind (B i) * -ind (A j)) = _
  rw [neg_mul_neg, neg_mul_neg]

theorem commRR_nonzero {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true)
    (hne : A ≠ B) : ∃ u w, comm (respR A) (respR B) u w ≠ 𝟘 := by
  cases exists_diff_or A B with
  | inl h =>
    obtain ⟨i, hAi, hBi⟩ := h
    obtain ⟨j, hBj⟩ := hB
    refine ⟨LV.leaf i, LV.leaf j, ?_⟩
    rw [commRR_entry A B (child_ne_of_sel hBj hBi).symm, hAi, hBi, hBj, ind_true, ind_false,
      one_mul, zero_mul, sub_zero']
    exact one_ne_zero'
  | inr h =>
    cases exists_diff_or B A with
    | inl h' =>
      obtain ⟨i, hBi, hAi⟩ := h'
      obtain ⟨j, hAj⟩ := hA
      refine ⟨LV.leaf i, LV.leaf j, ?_⟩
      rw [commRR_entry A B (child_ne_of_sel hAj hAi).symm, hAi, hBi, hAj, ind_true, ind_false,
        one_mul, zero_mul, zero_sub']
      intro e
      apply one_ne_zero' (K := QStar)
      rw [← neg_neg (𝟙 : QStar), e, neg_zero]
    | inr h' =>
      exfalso
      apply hne
      funext i
      cases hAi : A i with
      | true => exact (h i hAi).symm
      | false =>
        cases hBi : B i with
        | false => rfl
        | true => rw [h' i hBi] at hAi; exact (nomatch hAi)

/-- **`[R_A, R_B] ≠ 0` iff `A ≠ B`** (both nonempty). -/
theorem commRR_nonzero_iff {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true) :
    (∃ u w, comm (respR A) (respR B) u w ≠ 𝟘) ↔ A ≠ B :=
  ⟨fun ⟨u, w, h⟩ e => h (by rw [e]; exact comm_self _ u w), commRR_nonzero hA hB⟩

theorem commRR_zero_iff {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true) :
    IsZeroOp (comm (respR A) (respR B)) ↔ A = B := by
  constructor
  · intro h
    cases exists_diff_or A B with
    | inl hd =>
      obtain ⟨i, hAi, hBi⟩ := hd
      have hne : A ≠ B := fun e => by rw [e, hBi] at hAi; exact (nomatch hAi)
      obtain ⟨u, w, huw⟩ := commRR_nonzero hA hB hne
      exact absurd (h u w) huw
    | inr hd =>
      cases exists_diff_or B A with
      | inl hd' =>
        obtain ⟨i, hBi, hAi⟩ := hd'
        have hne : A ≠ B := fun e => by rw [e, hBi] at hAi; exact (nomatch hAi)
        obtain ⟨u, w, huw⟩ := commRR_nonzero hA hB hne
        exact absurd (h u w) huw
      | inr hd' =>
        funext i
        cases hAi : A i with
        | true => exact (hd i hAi).symm
        | false =>
          cases hBi : B i with
          | false => rfl
          | true => rw [hd' i hBi] at hAi; exact (nomatch hAi)
  · intro e
    rw [e]
    exact comm_self _

/-! ## Column sums and absorbing products -/

theorem respP_center_col (A : Child b → Bool) (u : LV b) : respP A u LV.center = 𝟘 := by
  cases u <;> rfl

theorem respP_center_row (A : Child b → Bool) (w : LV b) : respP A LV.center w = 𝟘 := by
  cases w <;> rfl

theorem respP_col_sum (A : Child b → Bool) (w : LV b) :
    sumC b (fun l => respP A (LV.leaf l) w) = 𝟘 := by
  have h := respP_row_sum A w
  rw [sumV_eq, respP_center_col, zero_add] at h
  rw [sumC_congr (fun l => respP_symm A (LV.leaf l) w)]
  exact h

theorem respP_absent {A : Child b → Bool} {l : Child b} (h : A l = false) (w : LV b) :
    respP A (LV.leaf l) w = 𝟘 := respP_absent_row A _ (Or.inr ⟨l, rfl, h⟩) w

theorem respP_absent' {A : Child b → Bool} {l : Child b} (h : A l = false) (u : LV b) :
    respP A u (LV.leaf l) = 𝟘 := by
  rw [respP_symm]
  exact respP_absent h u

theorem respR_absent' {A : Child b → Bool} {l : Child b} (h : A l = false) (u : LV b) :
    respR A u (LV.leaf l) = 𝟘 := by
  rw [respR_symm]
  exact respR_absent_row A h u

/-- If `A ⊆ B` then `P_B P_A = P_A`. -/
theorem opMul_respP_subset {A B : Child b → Bool} (hAB : ∀ l, A l = true → B l = true)
    (u w : LV b) : opMul (respP B) (respP A) u w = respP A u w := by
  show act (respP B) (fun x => respP A x w) u = _
  cases u with
  | center => rw [act_respP_center, respP_center_row]
  | leaf i =>
    rw [act_respP_leaf]
    have hs : sumC b (fun l => ind (K := QStar) (B l) * respP A (LV.leaf l) w) = 𝟘 := by
      have e : ∀ l, ind (K := QStar) (B l) * respP A (LV.leaf l) w = respP A (LV.leaf l) w :=
        fun l => by
          cases hl : A l with
          | false => rw [respP_absent hl, mul_zero]
          | true => rw [hAB l hl, ind_true, one_mul]
      rw [sumC_congr e]
      exact respP_col_sum A w
    unfold meanA
    rw [hs, mul_zero, sub_zero']
    cases hi : A i with
    | false => rw [respP_absent hi, mul_zero]
    | true => rw [hAB i hi, ind_true, one_mul]

/-- If `B ⊆ A` then `R_A P_B = P_B`. -/
theorem opMul_respR_respP_subset {A B : Child b → Bool} (hBA : ∀ l, B l = true → A l = true)
    (u w : LV b) : opMul (respR A) (respP B) u w = respP B u w := by
  show act (respR A) (fun x => respP B x w) u = _
  have e : ∀ l, ind (K := QStar) (A l) * (respP B (LV.leaf l) w + -respP B LV.center w) =
      respP B (LV.leaf l) w := fun l => by
    rw [respP_center_row, sub_zero']
    cases hl : B l with
    | false => rw [respP_absent hl, mul_zero]
    | true => rw [hBA l hl, ind_true, one_mul]
  cases u with
  | center =>
    rw [act_respR_center, sumC_congr e, respP_col_sum, neg_zero, respP_center_row]
  | leaf i => rw [act_respR_leaf, e]

/-! ## `P_A / P_B` -/

/-- The criterion for `[P_A, P_B] ≠ 0`. -/
def CritPP (A B : Child b → Bool) : Prop :=
  (∃ i, A i = true ∧ B i = true) ∧ (∃ i, A i = true ∧ B i = false) ∧
    (∃ i, B i = true ∧ A i = false)

theorem opMul_respP_disjoint {A B : Child b → Bool} (h : ∀ l, A l = true → B l = false)
    (u w : LV b) : opMul (respP A) (respP B) u w = 𝟘 := by
  rw [opMul_eq, respP_center_col, zero_mul, zero_add]
  exact sumC_eq_zero fun l => by
    cases hl : A l with
    | false => rw [respP_absent' hl, zero_mul]
    | true => rw [respP_absent (h l hl), mul_zero]

theorem commPP_zero_of_subset {A B : Child b → Bool} (hAB : ∀ l, A l = true → B l = true) :
    IsZeroOp (comm (respP A) (respP B)) := by
  intro u w
  show opMul (respP A) (respP B) u w + -opMul (respP B) (respP A) u w = 𝟘
  rw [opMul_symm (respP_symm B) (respP_symm A) u w, opMul_respP_subset hAB,
    opMul_respP_subset hAB, respP_symm A w u, add_neg_cancel]

theorem commPP_entry {A B : Child b → Bool} {i j : Child b} (hAi : A i = true)
    (hBi : B i = false) (hBj : B j = true) (hAj : A j = false) :
    comm (respP A) (respP B) (LV.leaf i) (LV.leaf j) =
      card b (fun l => A l && B l) * (inv (card b A) * inv (card b B)) := by
  show opMul (respP A) (respP B) (LV.leaf i) (LV.leaf j) +
    -opMul (respP B) (respP A) (LV.leaf i) (LV.leaf j) = _
  have h2 : opMul (respP B) (respP A) (LV.leaf i) (LV.leaf j) = 𝟘 := by
    rw [opMul_eq, respP_center_col, zero_mul, zero_add]
    exact sumC_eq_zero fun l => by rw [respP_absent hBi, zero_mul]
  have e : ∀ l, respP A (LV.leaf i) (LV.leaf l) * respP B (LV.leaf l) (LV.leaf j) =
      ind (A l && B l) * (inv (card b A) * inv (card b B)) := fun l => by
    cases hAl : A l with
    | false => rw [respP_absent' hAl, zero_mul, Bool.false_and, ind_false, zero_mul]
    | true =>
      cases hBl : B l with
      | false => rw [respP_absent hBl, mul_zero, Bool.and_false, ind_false, zero_mul]
      | true =>
        have hil : i ≠ l := (child_ne_of_sel hBl hBi).symm
        have hlj : l ≠ j := child_ne_of_sel hAl hAj
        rw [respP_leaf_leaf, respP_leaf_leaf, hAi, hAl, hBl, hBj, delta_ne _ hil, delta_ne _ hlj,
          Bool.and_self, ind_true, one_mul (𝟙 : QStar), one_mul (𝟘 + -inv (card b A)),
          one_mul (𝟘 + -inv (card b B)), zero_sub', zero_sub', neg_mul_neg]
        exact (one_mul _).symm
  rw [h2, sub_zero', opMul_eq, respP_center_col, zero_mul, zero_add, sumC_congr e, sumC_mul_right,
    ← card_eq_sum]

theorem commPP_entry_ne_zero {A B : Child b → Bool} {i j l : Child b} (hAi : A i = true)
    (hBi : B i = false) (hBj : B j = true) (hAj : A j = false) (hAl : A l = true)
    (hBl : B l = true) : comm (respP A) (respP B) (LV.leaf i) (LV.leaf j) ≠ 𝟘 := by
  rw [commPP_entry hAi hBi hBj hAj]
  have hl : (A l && B l) = true := by rw [hAl, hBl]; rfl
  exact mul_ne_zero' (card_ne_zero hl)
    (mul_ne_zero' (inv_ne_zero (card_ne_zero hAi)) (inv_ne_zero (card_ne_zero hBj)))

/-- Exhaustive dichotomy for `P_A / P_B`. -/
theorem commPP_cases (A B : Child b → Bool) :
    (CritPP A B ∧ ∃ u w, comm (respP A) (respP B) u w ≠ 𝟘) ∨
      (¬ CritPP A B ∧ IsZeroOp (comm (respP A) (respP B))) := by
  cases exists_inter_or A B with
  | inr hd =>
    refine Or.inr ⟨fun ⟨⟨l, hAl, hBl⟩, _, _⟩ => by rw [hd l hAl] at hBl; exact (nomatch hBl), ?_⟩
    intro u w
    show opMul (respP A) (respP B) u w + -opMul (respP B) (respP A) u w = 𝟘
    rw [opMul_respP_disjoint hd, opMul_respP_disjoint (fun l hBl => by
      cases hAl : A l with
      | false => rfl
      | true => rw [hd l hAl] at hBl; exact (nomatch hBl)), add_neg_cancel]
  | inl hI =>
    cases exists_diff_or A B with
    | inr hsub =>
      refine Or.inr ⟨fun ⟨_, ⟨l, hAl, hBl⟩, _⟩ => by rw [hsub l hAl] at hBl; exact (nomatch hBl),
        commPP_zero_of_subset hsub⟩
    | inl hAB =>
      cases exists_diff_or B A with
      | inr hsub =>
        refine Or.inr ⟨fun ⟨_, _, ⟨l, hBl, hAl⟩⟩ => by rw [hsub l hBl] at hAl; exact (nomatch hAl),
          (isZeroOp_comm_swap _ _).mpr (commPP_zero_of_subset hsub)⟩
      | inl hBA =>
        obtain ⟨l, hAl, hBl⟩ := hI
        obtain ⟨i, hAi, hBi⟩ := hAB
        obtain ⟨j, hBj, hAj⟩ := hBA
        exact Or.inl ⟨⟨⟨l, hAl, hBl⟩, ⟨i, hAi, hBi⟩, ⟨j, hBj, hAj⟩⟩,
          LV.leaf i, LV.leaf j, commPP_entry_ne_zero hAi hBi hBj hAj hAl hBl⟩

/-- **`[P_A, P_B] ≠ 0` iff `A∩B`, `A∖B` and `B∖A` are all nonempty.** -/
theorem commPP_nonzero_iff (A B : Child b → Bool) :
    (∃ u w, comm (respP A) (respP B) u w ≠ 𝟘) ↔ CritPP A B := by
  cases commPP_cases A B with
  | inl h => exact ⟨fun _ => h.1, fun _ => h.2⟩
  | inr h => exact ⟨fun ⟨u, w, huw⟩ => absurd (h.2 u w) huw, fun hc => absurd hc h.1⟩

theorem commPP_zero_iff (A B : Child b → Bool) :
    IsZeroOp (comm (respP A) (respP B)) ↔ ¬ CritPP A B := by
  cases commPP_cases A B with
  | inl h =>
    obtain ⟨u, w, huw⟩ := h.2
    exact ⟨fun hz => absurd (hz u w) huw, fun hn => absurd h.1 hn⟩
  | inr h => exact ⟨fun _ => h.1, fun _ => h.2⟩

/-- Nested `P`-responses commute. -/
theorem nested_respP_commute {A B : Child b → Bool} (hAB : ∀ l, A l = true → B l = true) :
    IsZeroOp (comm (respP A) (respP B)) := commPP_zero_of_subset hAB

/-- Nested **distinct** nonempty `R`-responses do not commute. -/
theorem nested_respR_noncommute {A B : Child b → Bool} (hA : ∃ i, A i = true)
    (hAB : ∀ l, A l = true → B l = true) (hne : A ≠ B) :
    ∃ u w, comm (respR A) (respR B) u w ≠ 𝟘 := by
  obtain ⟨i, hi⟩ := hA
  exact commRR_nonzero ⟨i, hi⟩ ⟨i, hAB i hi⟩ hne

/-! ## `R_A / P_B` and the reversed order -/

/-- The criterion for `[R_A, P_B] ≠ 0`. -/
def CritRP (A B : Child b → Bool) : Prop :=
  (∃ i, A i = true ∧ B i = true) ∧ (∃ i, B i = true ∧ A i = false)

theorem commRP_entry {A B : Child b → Bool} {j : Child b} (hBj : B j = true) (hAj : A j = false) :
    comm (respR A) (respP B) LV.center (LV.leaf j) =
      card b (fun l => A l && B l) * inv (card b B) := by
  show opMul (respR A) (respP B) LV.center (LV.leaf j) +
    -opMul (respP B) (respR A) LV.center (LV.leaf j) = _
  have h2 : opMul (respP B) (respR A) LV.center (LV.leaf j) = 𝟘 :=
    sumV_eq_zero fun x => by rw [respP_center_row, zero_mul]
  have e : ∀ l, respR A LV.center (LV.leaf l) * respP B (LV.leaf l) (LV.leaf j) =
      ind (A l && B l) * inv (card b B) := fun l => by
    cases hAl : A l with
    | false => rw [respR_absent' hAl, zero_mul, Bool.false_and, ind_false, zero_mul]
    | true =>
      cases hBl : B l with
      | false => rw [respP_absent hBl, mul_zero, Bool.and_false, ind_false, zero_mul]
      | true =>
        have hlj : l ≠ j := child_ne_of_sel hAl hAj
        show -ind (A l) * respP B (LV.leaf l) (LV.leaf j) = _
        rw [respP_leaf_leaf, hAl, hBl, hBj, delta_ne _ hlj, Bool.and_self, ind_true,
          one_mul (𝟙 : QStar), one_mul (𝟘 + -inv (card b B)), zero_sub', neg_mul_neg]
  rw [h2, sub_zero', opMul_eq, respP_center_row, mul_zero, zero_add, sumC_congr e,
    sumC_mul_right, ← card_eq_sum]

theorem opMul_respR_respP_disjoint {A B : Child b → Bool} (h : ∀ l, A l = true → B l = false)
    (u w : LV b) : opMul (respR A) (respP B) u w = 𝟘 := by
  rw [opMul_eq, respP_center_row, mul_zero, zero_add]
  exact sumC_eq_zero fun l => by
    cases hl : A l with
    | false => rw [respR_absent' hl, zero_mul]
    | true => rw [respP_absent (h l hl), mul_zero]

theorem opMul_respP_respR_disjoint {A B : Child b → Bool} (h : ∀ l, A l = true → B l = false)
    (u w : LV b) : opMul (respP B) (respR A) u w = 𝟘 := by
  rw [opMul_eq, respP_center_col, zero_mul, zero_add]
  exact sumC_eq_zero fun l => by
    cases hl : A l with
    | false => rw [respR_absent_row A hl, mul_zero]
    | true => rw [respP_absent' (h l hl), zero_mul]

/-- Exhaustive dichotomy for `R_A / P_B`. -/
theorem commRP_cases (A B : Child b → Bool) :
    (CritRP A B ∧ ∃ u w, comm (respR A) (respP B) u w ≠ 𝟘) ∨
      (¬ CritRP A B ∧ IsZeroOp (comm (respR A) (respP B))) := by
  cases exists_inter_or A B with
  | inr hd =>
    refine Or.inr ⟨fun ⟨⟨l, hAl, hBl⟩, _⟩ => by rw [hd l hAl] at hBl; exact (nomatch hBl), ?_⟩
    intro u w
    show opMul (respR A) (respP B) u w + -opMul (respP B) (respR A) u w = 𝟘
    rw [opMul_respR_respP_disjoint hd, opMul_respP_respR_disjoint hd, add_neg_cancel]
  | inl hI =>
    cases exists_diff_or B A with
    | inr hsub =>
      refine Or.inr ⟨fun ⟨_, ⟨l, hBl, hAl⟩⟩ => by rw [hsub l hBl] at hAl; exact (nomatch hAl), ?_⟩
      intro u w
      show opMul (respR A) (respP B) u w + -opMul (respP B) (respR A) u w = 𝟘
      rw [opMul_symm (respR_symm A) (respP_symm B) u w, opMul_respR_respP_subset hsub,
        opMul_respR_respP_subset hsub, respP_symm B w u, add_neg_cancel]
    | inl hBA =>
      obtain ⟨l, hAl, hBl⟩ := hI
      obtain ⟨j, hBj, hAj⟩ := hBA
      refine Or.inl ⟨⟨⟨l, hAl, hBl⟩, ⟨j, hBj, hAj⟩⟩, LV.center, LV.leaf j, ?_⟩
      rw [commRP_entry hBj hAj]
      have hl : (A l && B l) = true := by rw [hAl, hBl]; rfl
      exact mul_ne_zero' (card_ne_zero hl) (inv_ne_zero (card_ne_zero hBj))

/-- **`[R_A, P_B] ≠ 0` iff `A∩B` and `B∖A` are nonempty.** -/
theorem commRP_nonzero_iff (A B : Child b → Bool) :
    (∃ u w, comm (respR A) (respP B) u w ≠ 𝟘) ↔ CritRP A B := by
  cases commRP_cases A B with
  | inl h => exact ⟨fun _ => h.1, fun _ => h.2⟩
  | inr h => exact ⟨fun ⟨u, w, huw⟩ => absurd (h.2 u w) huw, fun hc => absurd hc h.1⟩

theorem commRP_zero_iff (A B : Child b → Bool) :
    IsZeroOp (comm (respR A) (respP B)) ↔ ¬ CritRP A B := by
  cases commRP_cases A B with
  | inl h =>
    obtain ⟨u, w, huw⟩ := h.2
    exact ⟨fun hz => absurd (hz u w) huw, fun hn => absurd h.1 hn⟩
  | inr h => exact ⟨fun _ => h.1, fun _ => h.2⟩

/-- **Reversed order** `[P_B, R_A]`: the same criterion. -/
theorem commPR_nonzero_iff (A B : Child b → Bool) :
    (∃ u w, comm (respP B) (respR A) u w ≠ 𝟘) ↔ CritRP A B := by
  rw [← commRP_nonzero_iff]
  constructor
  · intro ⟨u, w, h⟩
    refine ⟨u, w, fun e => h ?_⟩
    rw [comm_antisymm, e, neg_zero]
  · intro ⟨u, w, h⟩
    refine ⟨u, w, fun e => h ?_⟩
    rw [comm_antisymm, e, neg_zero]

theorem commPR_zero_iff (A B : Child b → Bool) :
    IsZeroOp (comm (respP B) (respR A)) ↔ ¬ CritRP A B := by
  rw [isZeroOp_comm_swap]
  exact commRP_zero_iff A B

end LocalStar
end
