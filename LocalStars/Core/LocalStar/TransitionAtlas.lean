module

public import LocalStar.Census

@[expose] public section

/-!
# Construction-transition atlas: classification of ordered pairs of configurations (Task 10, §10)

An ordered pair of nonempty boundary configurations `(B, B')` of the local star is classified by

* its **reduction type** `(B r, B' r)`: `RR` (both center-retained), `PP` (both
  center-eliminated), `RP`, `PR` (mixed; on the common labelled carrier `LV b` every pair of
  zero-extended responses is comparable, so mixed pairs are admissible);
* the **relation of the retained child selections** `A = leafSel B`, `A' = leafSel B'`, with the
  three Boolean region tests `x = [A∖A' ≠ ∅]`, `y = [A'∖A ≠ ∅]`, `z = [A∩A' ≠ ∅]`:
  `relEq` (`A = A'`), `relFwd` (`A ⊊ A'`), `relBwd` (`A' ⊊ A`), `relDisj` (non-nested, disjoint),
  `relOver` (non-nested, overlapping).  Exactly one relation holds (`rel_exactly_one`), and each
  has its intended meaning (`relEq_iff`, `relFwd_iff`, `relBwd_iff`, `relDisj_iff`,
  `relOver_iff`).

General-arity class laws (from the exact criteria):

* `PP`: `[P_A, P_{A'}] ≠ 0` iff `relOver` (`commPP_nonzero_iff_over`);
* `RP`: `[R_A, P_{A'}] ≠ 0` iff `relOver`, or `relFwd` with `A ≠ ∅` (`commRP_nonzero_iff_class`);
* `RR`: `[R_A, R_{A'}] = 0` iff `A = ∅`, `A' = ∅` or `A = A'` (`commRR_zero_iff_class`).

The `b = 4` table (`table_RR`, `table_PP`, `table_RP`, `table_PR`) gives, for every reduction type
and relation class, the number of ordered labelled pairs with zero and with nonzero commutator,
by Lean kernel evaluation of the proved-exact criterion over all 961 pairs.  Labelled pairs are
counted, not distinct operators (the five singleton configurations, all with response `0`, are
counted separately).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Region tests and relation classes -/

/-- `[A ∖ A' ≠ ∅]`. -/
def regD (A A' : Child b → Bool) : Bool := anyC b (fun i => A i && !A' i)

/-- `[A ∩ A' ≠ ∅]`. -/
def regI (A A' : Child b → Bool) : Bool := anyC b (fun i => A i && A' i)

def relEq (A A' : Child b → Bool) : Bool := !regD A A' && !regD A' A
def relFwd (A A' : Child b → Bool) : Bool := !regD A A' && regD A' A
def relBwd (A A' : Child b → Bool) : Bool := regD A A' && !regD A' A
def relDisj (A A' : Child b → Bool) : Bool := regD A A' && regD A' A && !regI A A'
def relOver (A A' : Child b → Bool) : Bool := regD A A' && regD A' A && regI A A'

theorem regD_true_iff (A A' : Child b → Bool) :
    regD A A' = true ↔ ∃ i, A i = true ∧ A' i = false := anyC_andNot_iff A A'

theorem regD_false_iff (A A' : Child b → Bool) :
    regD A A' = false ↔ ∀ i, A i = true → A' i = true := by
  constructor
  · intro h i hi
    cases hA' : A' i with
    | true => rfl
    | false =>
      have h2 := (regD_true_iff A A').mpr ⟨i, hi, hA'⟩
      rw [h] at h2
      exact nomatch h2
  · intro h
    cases hr : regD A A' with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hi'⟩ := (regD_true_iff A A').mp hr
      rw [h i hi] at hi'
      exact nomatch hi'

theorem regI_true_iff (A A' : Child b → Bool) :
    regI A A' = true ↔ ∃ i, A i = true ∧ A' i = true := anyC_and_iff A A'

theorem regI_false_iff (A A' : Child b → Bool) :
    regI A A' = false ↔ ∀ i, A i = true → A' i = false := by
  constructor
  · intro h i hi
    cases hA' : A' i with
    | false => rfl
    | true =>
      have h2 := (regI_true_iff A A').mpr ⟨i, hi, hA'⟩
      rw [h] at h2
      exact nomatch h2
  · intro h
    cases hr : regI A A' with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hi'⟩ := (regI_true_iff A A').mp hr
      rw [h i hi] at hi'
      exact nomatch hi'

/-- **Coverage and exclusivity**: exactly one relation class holds for every pair. -/
theorem rel_exactly_one (A A' : Child b → Bool) :
    (relEq A A' || relFwd A A' || relBwd A A' || relDisj A A' || relOver A A') = true ∧
    (relEq A A' && relFwd A A') = false ∧ (relEq A A' && relBwd A A') = false ∧
    (relEq A A' && relDisj A A') = false ∧ (relEq A A' && relOver A A') = false ∧
    (relFwd A A' && relBwd A A') = false ∧ (relFwd A A' && relDisj A A') = false ∧
    (relFwd A A' && relOver A A') = false ∧ (relBwd A A' && relDisj A A') = false ∧
    (relBwd A A' && relOver A A') = false ∧ (relDisj A A' && relOver A A') = false := by
  unfold relEq relFwd relBwd relDisj relOver
  cases regD A A' <;> cases regD A' A <;> cases regI A A' <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sel_ext {A A' : Child b → Bool} (h1 : ∀ i, A i = true → A' i = true)
    (h2 : ∀ i, A' i = true → A i = true) : A = A' := by
  funext i
  cases hA : A i with
  | true => exact (h1 i hA).symm
  | false =>
    cases hA' : A' i with
    | false => rfl
    | true => rw [h2 i hA'] at hA; exact nomatch hA

theorem relEq_iff (A A' : Child b → Bool) : relEq A A' = true ↔ A = A' := by
  unfold relEq
  constructor
  · intro h
    cases h1 : regD A A' with
    | true => rw [h1] at h; exact nomatch h
    | false =>
      cases h2 : regD A' A with
      | true => rw [h1, h2] at h; exact nomatch h
      | false => exact sel_ext ((regD_false_iff A A').mp h1) ((regD_false_iff A' A).mp h2)
  · intro e
    subst e
    have h := (regD_false_iff A A).mpr (fun _ hi => hi)
    rw [h]
    rfl

theorem relFwd_iff (A A' : Child b → Bool) :
    relFwd A A' = true ↔ (∀ i, A i = true → A' i = true) ∧ ∃ i, A' i = true ∧ A i = false := by
  unfold relFwd
  cases h1 : regD A A' <;> cases h2 : regD A' A
  · exact ⟨(fun h => nomatch h), fun ⟨_, h⟩ => absurd ((regD_true_iff A' A).mpr h) (by rw [h2]; exact fun e => nomatch e)⟩
  · exact ⟨fun _ => ⟨(regD_false_iff A A').mp h1, (regD_true_iff A' A).mp h2⟩, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun ⟨h, _⟩ => absurd ((regD_false_iff A A').mpr h) (by rw [h1]; exact fun e => nomatch e)⟩
  · exact ⟨(fun h => nomatch h), fun ⟨h, _⟩ => absurd ((regD_false_iff A A').mpr h) (by rw [h1]; exact fun e => nomatch e)⟩

theorem relBwd_iff (A A' : Child b → Bool) :
    relBwd A A' = true ↔ (∀ i, A' i = true → A i = true) ∧ ∃ i, A i = true ∧ A' i = false := by
  unfold relBwd
  cases h1 : regD A A' <;> cases h2 : regD A' A
  · exact ⟨(fun h => nomatch h), fun ⟨_, h⟩ => absurd ((regD_true_iff A A').mpr h) (by rw [h1]; exact fun e => nomatch e)⟩
  · exact ⟨(fun h => nomatch h), fun ⟨_, h⟩ => absurd ((regD_true_iff A A').mpr h) (by rw [h1]; exact fun e => nomatch e)⟩
  · exact ⟨fun _ => ⟨(regD_false_iff A' A).mp h2, (regD_true_iff A A').mp h1⟩, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun ⟨h, _⟩ => absurd ((regD_false_iff A' A).mpr h) (by rw [h2]; exact fun e => nomatch e)⟩

/-- Non-nested: both differences are nonempty. -/
def NonNested (A A' : Child b → Bool) : Prop :=
  (∃ i, A i = true ∧ A' i = false) ∧ ∃ i, A' i = true ∧ A i = false

theorem relDisj_iff (A A' : Child b → Bool) :
    relDisj A A' = true ↔ NonNested A A' ∧ ∀ i, A i = true → A' i = false := by
  unfold relDisj
  constructor
  · intro h
    cases h1 : regD A A' <;> cases h2 : regD A' A <;> cases h3 : regI A A' <;> rw [h1, h2, h3] at h <;>
      first | exact Bool.noConfusion h |
        exact ⟨⟨(regD_true_iff A A').mp h1, (regD_true_iff A' A).mp h2⟩, (regI_false_iff A A').mp h3⟩
  · intro ⟨⟨d1, d2⟩, hI⟩
    rw [(regD_true_iff A A').mpr d1, (regD_true_iff A' A).mpr d2, (regI_false_iff A A').mpr hI]
    rfl

theorem relOver_iff (A A' : Child b → Bool) :
    relOver A A' = true ↔ NonNested A A' ∧ ∃ i, A i = true ∧ A' i = true := by
  unfold relOver
  constructor
  · intro h
    cases h1 : regD A A' <;> cases h2 : regD A' A <;> cases h3 : regI A A' <;> rw [h1, h2, h3] at h <;>
      first | exact Bool.noConfusion h |
        exact ⟨⟨(regD_true_iff A A').mp h1, (regD_true_iff A' A).mp h2⟩, (regI_true_iff A A').mp h3⟩
  · intro ⟨⟨d1, d2⟩, hI⟩
    rw [(regD_true_iff A A').mpr d1, (regD_true_iff A' A).mpr d2, (regI_true_iff A A').mpr hI]
    rfl

/-! ## General-arity class laws -/

/-- **`PP` class law**: `[P_A, P_{A'}] ≠ 0` iff the selections overlap without nesting. -/
theorem commPP_nonzero_iff_over (A A' : Child b → Bool) :
    (∃ u w, comm (respP A) (respP A') u w ≠ 𝟘) ↔ relOver A A' = true := by
  rw [commPP_nonzero_iff, relOver_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩

/-- **`RP` class law**: `[R_A, P_{A'}] ≠ 0` iff `relOver`, or `relFwd` with `A ≠ ∅`. -/
theorem commRP_nonzero_iff_class (A A' : Child b → Bool) :
    (∃ u w, comm (respR A) (respP A') u w ≠ 𝟘) ↔
      relOver A A' = true ∨ (relFwd A A' = true ∧ ∃ i, A i = true) := by
  rw [commRP_nonzero_iff, relOver_iff, relFwd_iff]
  constructor
  · intro ⟨⟨i, hi, hi'⟩, ⟨l, hl', hl⟩⟩
    cases hr : regD A A' with
    | true => exact Or.inl ⟨⟨(regD_true_iff A A').mp hr, ⟨l, hl', hl⟩⟩, ⟨i, hi, hi'⟩⟩
    | false => exact Or.inr ⟨⟨(regD_false_iff A A').mp hr, ⟨l, hl', hl⟩⟩, ⟨i, hi⟩⟩
  · intro h
    cases h with
    | inl h => exact ⟨h.2, h.1.2⟩
    | inr h =>
      obtain ⟨⟨hs, hd⟩, ⟨i, hi⟩⟩ := h
      exact ⟨⟨i, hi, hs i hi⟩, hd⟩

/-- **`RR` class law**: `[R_A, R_{A'}] = 0` iff `A = ∅`, `A' = ∅` or `A = A'`. -/
theorem commRR_zero_iff_class (A A' : Child b → Bool) :
    IsZeroOp (comm (respR A) (respR A')) ↔
      (∀ i, A i = false) ∨ (∀ i, A' i = false) ∨ A = A' := by
  constructor
  · intro h
    cases hA : anyC b A with
    | false => exact Or.inl ((anyC_false_iff b A).mp hA)
    | true =>
      cases hA' : anyC b A' with
      | false => exact Or.inr (Or.inl ((anyC_false_iff b A').mp hA'))
      | true =>
        exact Or.inr (Or.inr ((commRR_zero_iff ((anyC_true_iff b A).mp hA)
          ((anyC_true_iff b A').mp hA')).mp h))
  · intro h
    cases h with
    | inl h => exact comm_zero_left (respR_empty A h)
    | inr h =>
      cases h with
      | inl h => exact comm_zero_right (respR_empty A' h)
      | inr h => rw [h]; exact comm_self _

/-! ## The `b = 4` transition table -/

def n15 : TreeN := ten + five
def n16 : TreeN := TreeN.succ n15
def n50 : TreeN := five * ten
def n60 : TreeN := six * ten

/-- Number of ordered pairs of `b = 4` configurations with reduction type `(cB, cB')`, relation
class `rel` and commutator status `nz` (`true` = nonzero). -/
def tcount (cB cB' : Bool) (rel : (Child four → Bool) → (Child four → Bool) → Bool) (nz : Bool) : TreeN :=
  countP (fun p => (p.1 LV.center == cB) && (p.2 LV.center == cB') && rel (leafSel p.1) (leafSel p.2) &&
    (nonzeroCommB p == nz)) (prodL (configs four) (configs four))

/-- One row of the table: `(zero, nonzero)` counts for the five relation classes. -/
def trow (cB cB' : Bool) : List (TreeN × TreeN) :=
  [(tcount cB cB' relEq false, tcount cB cB' relEq true),
   (tcount cB cB' relFwd false, tcount cB cB' relFwd true),
   (tcount cB cB' relBwd false, tcount cB cB' relBwd true),
   (tcount cB cB' relDisj false, tcount cB cB' relDisj true),
   (tcount cB cB' relOver false, tcount cB cB' relOver true)]

/-- **`RR` row** (both centers retained, 256 pairs): equal `16/0`, forward-nested `15/50`,
backward-nested `15/50`, disjoint `0/50`, overlapping `0/60` (zero/nonzero). -/
theorem table_RR : trow true true =
    [(n16, TreeN.zero), (n15, n50), (n15, n50), (TreeN.zero, n50), (TreeN.zero, n60)] := by
  decide +kernel

/-- **`PP` row** (both centers eliminated, 225 pairs): only overlapping pairs fail to commute. -/
theorem table_PP : trow false false =
    [(n15, TreeN.zero), (n50, TreeN.zero), (n50, TreeN.zero), (n50, TreeN.zero), (TreeN.zero, n60)] := by
  decide +kernel

/-- **`RP` row** (`R_A` against `P_{A'}`, 240 pairs). -/
theorem table_RP : trow true false =
    [(n15, TreeN.zero), (n15, n50), (n50, TreeN.zero), (n50, TreeN.zero), (TreeN.zero, n60)] := by
  decide +kernel

/-- **`PR` row** (`P_A` against `R_{A'}`, 240 pairs): the mirror of `RP`. -/
theorem table_PR : trow false true =
    [(n15, TreeN.zero), (n50, TreeN.zero), (n15, n50), (n50, TreeN.zero), (TreeN.zero, n60)] := by
  decide +kernel

end LocalStar
end
