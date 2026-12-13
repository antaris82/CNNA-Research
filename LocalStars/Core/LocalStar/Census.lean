module

public import LocalStar.Classification

@[expose] public section

/-!
# C9/C11. The configuration-level commutator criterion and the `b = 4` endpoints

`critB B B'` is a Boolean criterion on pairs of boundaries; `critB_spec` proves that it holds
**iff** the commutator `[Λ_B, Λ_B']` of the zero-extended DtN matrices has a nonzero entry, for
**all** boundaries (duplicate zero responses included).  Through `critB_spec` the proposition
"`[Λ_B, Λ_B']` has a nonzero entry" becomes decidable (`decNonzeroComm`), so the census below
literally counts nonzero commutators.

**Endpoints at `b = 4`** (intrinsic counts written positionally from `ten := five * two`):
* `configs_count_four` — `31` nonempty boundary configurations;
* `singletons_count_four` — `5` singleton configurations (all with zero operator);
* `reps_count_four` — `27` distinct zero-extended DtN operators;
* `pairs_count_four` — `31 × 31 = 961` ordered pairs;
* `census_nonzero_four` — `490` ordered pairs with nonzero commutator (kernel evaluation);
* `census_zero_four` — `471` ordered pairs with vanishing commutator.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! ## Configuration-level criterion -/

/-- Boolean disagreement. -/
def boolNe (x y : Bool) : Bool :=
  match x with
  | true => !y
  | false => y

theorem boolNe_true_iff (x y : Bool) : boolNe x y = true ↔ x ≠ y := by
  cases x with
  | false =>
    cases y with
    | false => exact ⟨fun h => (nomatch h), fun h => absurd rfl h⟩
    | true => exact ⟨fun _ h => (nomatch h), fun _ => rfl⟩
  | true =>
    cases y with
    | false => exact ⟨fun _ h => (nomatch h), fun _ => rfl⟩
    | true => exact ⟨fun h => (nomatch h), fun h => absurd rfl h⟩

/-- The Boolean commutator criterion on boundary configurations. -/
def critB (B B' : LV b → Bool) : Bool :=
  match B LV.center, B' LV.center with
  | true, true => anyC b (leafSel B) && anyC b (leafSel B') &&
      anyC b (fun i => boolNe (leafSel B i) (leafSel B' i))
  | false, false => anyC b (fun i => leafSel B i && leafSel B' i) &&
      anyC b (fun i => leafSel B i && !leafSel B' i) && anyC b (fun i => leafSel B' i && !leafSel B i)
  | true, false => anyC b (fun i => leafSel B i && leafSel B' i) &&
      anyC b (fun i => leafSel B' i && !leafSel B i)
  | false, true => anyC b (fun i => leafSel B' i && leafSel B i) &&
      anyC b (fun i => leafSel B i && !leafSel B' i)

theorem comm_congr {X X' Y Y' : Op b} (hX : ∀ u w, X u w = X' u w) (hY : ∀ u w, Y u w = Y' u w)
    (u w : LV b) : comm X Y u w = comm X' Y' u w := by
  show sumV b (fun x => X u x * Y x w) + -sumV b (fun x => Y u x * X x w) =
    sumV b (fun x => X' u x * Y' x w) + -sumV b (fun x => Y' u x * X' x w)
  have h1 : ∀ x, X u x * Y x w = X' u x * Y' x w := fun x => by rw [hX u x, hY x w]
  have h2 : ∀ x, Y u x * X x w = Y' u x * X' x w := fun x => by rw [hY u x, hX x w]
  rw [sumV_congr h1, sumV_congr h2]

theorem nonzero_congr {X X' : Op b} (h : ∀ u w, X u w = X' u w) :
    (∃ u w, X u w ≠ 𝟘) ↔ (∃ u w, X' u w ≠ 𝟘) :=
  ⟨fun ⟨u, w, hu⟩ => ⟨u, w, by rw [← h]; exact hu⟩, fun ⟨u, w, hu⟩ => ⟨u, w, by rw [h]; exact hu⟩⟩

theorem not_nonzero_of_zero {X : Op b} (h : IsZeroOp X) : ¬ ∃ u w, X u w ≠ 𝟘 :=
  fun ⟨u, w, hu⟩ => hu (h u w)

theorem anyC_and_iff (A B : Child b → Bool) :
    anyC b (fun i => A i && B i) = true ↔ ∃ i, A i = true ∧ B i = true := by
  rw [anyC_true_iff]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, (and_true_iff' _ _).mp hi⟩, fun ⟨i, hi⟩ => ⟨i, (and_true_iff' _ _).mpr hi⟩⟩

theorem anyC_andNot_iff (A B : Child b → Bool) :
    anyC b (fun i => A i && !B i) = true ↔ ∃ i, A i = true ∧ B i = false := by
  rw [anyC_true_iff]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, (and_not_true_iff _ _).mp hi⟩,
    fun ⟨i, hi⟩ => ⟨i, (and_not_true_iff _ _).mpr hi⟩⟩

theorem fun_ne_iff (A B : Child b → Bool) : A ≠ B ↔ anyC b (fun i => boolNe (A i) (B i)) = true := by
  rw [anyC_true_iff]
  constructor
  · intro hne
    cases h : anyC b (fun i => boolNe (A i) (B i)) with
    | true => exact (anyC_true_iff b _).mp h
    | false =>
      exfalso
      apply hne
      funext i
      have h2 := (anyC_false_iff b _).mp h i
      cases hA : A i <;> cases hB : B i <;> first
        | rfl
        | (rw [hA, hB] at h2; exact (nomatch h2))
  · intro ⟨i, hi⟩ e
    rw [e] at hi
    exact (boolNe_true_iff _ _).mp hi rfl

/-- **The configuration-level criterion is exact**, for all boundaries. -/
theorem critB_spec (B B' : LV b → Bool) :
    (∃ u w, comm (dtnMat B) (dtnMat B') u w ≠ 𝟘) ↔ critB B B' = true := by
  rw [nonzero_congr (comm_congr (dtnMat_eq_nf B) (dtnMat_eq_nf B'))]
  unfold critB
  cases hc : B LV.center with
  | true =>
    cases hc' : B' LV.center with
    | true =>
      rw [nf_retained hc, nf_retained hc']
      show _ ↔ (anyC b (leafSel B) && anyC b (leafSel B') &&
        anyC b (fun i => boolNe (leafSel B i) (leafSel B' i))) = true
      cases hA : anyC b (leafSel B) with
      | false =>
        refine ⟨fun h => absurd h (not_nonzero_of_zero (comm_zero_left
          (respR_empty _ ((anyC_false_iff b _).mp hA)))), fun h => (nomatch h)⟩
      | true =>
        cases hA' : anyC b (leafSel B') with
        | false =>
          refine ⟨fun h => absurd h (not_nonzero_of_zero (comm_zero_right
            (respR_empty _ ((anyC_false_iff b _).mp hA')))), fun h => (nomatch h)⟩
        | true =>
          show _ ↔ anyC b (fun i => boolNe (leafSel B i) (leafSel B' i)) = true
          rw [commRR_nonzero_iff ((anyC_true_iff b _).mp hA) ((anyC_true_iff b _).mp hA')]
          exact fun_ne_iff _ _
    | false =>
      rw [nf_retained hc, nf_eliminated hc', commRP_nonzero_iff]
      show _ ↔ (anyC b (fun i => leafSel B i && leafSel B' i) &&
        anyC b (fun i => leafSel B' i && !leafSel B i)) = true
      rw [and_true_iff', anyC_and_iff, anyC_andNot_iff]
      rfl
  | false =>
    cases hc' : B' LV.center with
    | true =>
      rw [nf_eliminated hc, nf_retained hc', commPR_nonzero_iff]
      show _ ↔ (anyC b (fun i => leafSel B' i && leafSel B i) &&
        anyC b (fun i => leafSel B i && !leafSel B' i)) = true
      rw [and_true_iff', anyC_and_iff, anyC_andNot_iff]
      rfl
    | false =>
      rw [nf_eliminated hc, nf_eliminated hc', commPP_nonzero_iff]
      show _ ↔ (anyC b (fun i => leafSel B i && leafSel B' i) &&
        anyC b (fun i => leafSel B i && !leafSel B' i) &&
        anyC b (fun i => leafSel B' i && !leafSel B i)) = true
      rw [and_true_iff', and_true_iff', anyC_and_iff, anyC_andNot_iff, anyC_andNot_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Nonvanishing of a configuration commutator is decidable through `critB_spec`. -/
instance decNonzeroComm (B B' : LV b → Bool) :
    Decidable (∃ u w, comm (dtnMat B) (dtnMat B') u w ≠ 𝟘) :=
  decidable_of_iff (critB B B' = true) (critB_spec B B').symm

/-! ## Ordered pairs -/

/-- All ordered pairs of two lists. -/
def prodL {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: l, m => appL (mapL (fun y => (x, y)) m) (prodL l m)

theorem countL_prodL {α β : Type} (l : List α) (m : List β) :
    countL (prodL l m) = countL l * countL m := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show countL (appL _ _) = TreeN.succ (countL l) * countL m
    rw [countL_appL, countL_mapL, ih, TreeN.succ_mul]

/-- The Boolean test "the commutator of the pair has a nonzero entry". -/
def nonzeroCommB (p : (LV b → Bool) × (LV b → Bool)) : Bool :=
  decide (∃ u w, comm (dtnMat p.1) (dtnMat p.2) u w ≠ 𝟘)

theorem nonzeroCommB_iff (p : (LV b → Bool) × (LV b → Bool)) :
    nonzeroCommB p = true ↔ ∃ u w, comm (dtnMat p.1) (dtnMat p.2) u w ≠ 𝟘 :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-! ## Intrinsic numerals (no decimal literals) -/

def three : TreeN := TreeN.succ TreeN.two
def four : TreeN := TreeN.succ three
def five : TreeN := TreeN.succ four
def six : TreeN := TreeN.succ five
def seven : TreeN := TreeN.succ six
def nine : TreeN := TreeN.succ (TreeN.succ seven)
def ten : TreeN := five * TreeN.two
def hundred : TreeN := ten * ten

def n27 : TreeN := TreeN.two * ten + seven
def n31 : TreeN := three * ten + TreeN.one
def n471 : TreeN := four * hundred + seven * ten + TreeN.one
def n490 : TreeN := four * hundred + nine * ten
def n961 : TreeN := nine * hundred + six * ten + TreeN.one

/-! ## The `b = 4` endpoints -/

/-- **31 nonempty boundary configurations** at `b = 4`. -/
theorem configs_count_four : countL (configs four) = n31 := by
  apply TreeN.add_right_cancel (k := TreeN.one)
  rw [configs_count]
  rfl

/-- **5 singleton configurations** at `b = 4` (`b + 1`), each with the zero operator. -/
theorem singletons_count_four : countP singletonB (configs four) = five := singletons_count four

/-- **27 distinct zero-extended DtN operators** at `b = 4`. -/
theorem reps_count_four : countL (reps four) = n27 := by
  apply TreeN.add_right_cancel (k := five)
  show countL (reps four) + TreeN.succ four = _
  rw [reps_count]
  rfl

/-- **961 ordered pairs** of nonempty configurations at `b = 4`. -/
theorem pairs_count_four : countL (prodL (configs four) (configs four)) = n961 := by
  rw [countL_prodL, configs_count_four]
  decide +kernel

/-- **490 ordered pairs with nonzero commutator** at `b = 4` (Lean kernel evaluation of the
proved-exact criterion over all `961` pairs). -/
theorem census_nonzero_four :
    countP nonzeroCommB (prodL (configs four) (configs four)) = n490 := by
  decide +kernel

/-- **471 ordered pairs with vanishing commutator** at `b = 4`. -/
theorem census_zero_four :
    countP (fun p => !nonzeroCommB p) (prodL (configs four) (configs four)) = n471 := by
  have h := countP_add_not nonzeroCommB (prodL (configs four) (configs four))
  rw [census_nonzero_four, pairs_count_four] at h
  apply TreeN.add_left_cancel (k := n490)
  rw [h]
  decide +kernel

end LocalStar
end
