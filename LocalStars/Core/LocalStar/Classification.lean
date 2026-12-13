module

public import LocalStar.Commutators
public import LocalStar.DtN

@[expose] public section

/-!
# C9. Exact classification of nonempty terminal sets and their DtN operators

**Operator equality** (`dtnMat_eq_iff`).  For nonempty boundaries `B, B'` the zero-extended DtN
matrices coincide iff `B = B'`, or both are singletons (exactly one selected vertex).  All `b + 1`
singletons give the zero operator (`dtnMat_zero_iff`), and no other nonempty boundary does.

**Kernel/rank descriptions.**  `R_A` (center retained) has kernel "constant on `{r} ∪ A`" and range
"supported on `{r} ∪ A`, total zero"; `P_A` has kernel "constant on `A`" and range "supported on
`A`, total zero" (`respR_kernel`, `respR_range`, `respP_kernel`, `respP_range`).

**Counting** (general arity, intrinsic counts `TreeN`):
* `configs b` enumerates the nonempty boundaries without repetition (`mem_configs`,
  `nodup_configs`); `countL (configs b) + 1 = 2^(b+1)` (`configs_count`);
* exactly `b + 1` of them are singletons (`singletons_count`);
* `reps b` is a complete system of pairwise operator-distinct representatives
  (`reps_cover`, `reps_distinct`) with `countL (reps b) + (b + 1) = 2^(b+1)` (`reps_count`),
  i.e. there are exactly `2^(b+1) − b − 1` distinct zero-extended DtN operators.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! ## Operator equality -/

theorem ind_injective {x y : Bool} (h : ind (K := QStar) x = ind y) : x = y := by
  cases x with
  | false =>
    cases y with
    | false => rfl
    | true => exact absurd h.symm one_ne_zero'
  | true =>
    cases y with
    | false => exact absurd h one_ne_zero'
    | true => rfl

theorem neg_eq_zero' {x : QStar} (h : -x = 𝟘) : x = 𝟘 := by
  rw [← neg_neg x, h, neg_zero]

theorem respR_zero_iff (A : Child b → Bool) : IsZeroOp (respR A) ↔ ∀ i, A i = false := by
  constructor
  · intro h i
    have h2 : -ind (K := QStar) (A i) = 𝟘 := h LV.center (LV.leaf i)
    exact ind_injective (neg_eq_zero' h2)
  · exact respR_empty A

theorem respP_diag_ne_zero {A : Child b → Bool} {i : Child b} (hi : A i = true)
    (h1 : cnt b A ≠ TreeN.one) : respP A (LV.leaf i) (LV.leaf i) ≠ 𝟘 := by
  rw [respP_diag A hi]
  intro e
  apply h1
  have e2 : (𝟙 : QStar) = inv (card b A) := (sub_eq_zero_iff _ _).mp e
  have hk := mul_inv_self (card_ne_zero (K := QStar) hi)
  rw [← e2, mul_one] at hk
  apply natCast_injective (K := QStar)
  rw [natCast_one]
  exact hk

theorem respP_zero_iff {A : Child b → Bool} (hA : ∃ i, A i = true) :
    IsZeroOp (respP A) ↔ cnt b A = TreeN.one := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hA
    match TreeN.decEq (cnt b A) TreeN.one with
    | isTrue e => exact e
    | isFalse ne => exact absurd (h _ _) (respP_diag_ne_zero hi ne)
  · exact respP_singleton A

/-- Boolean equality of intrinsic counts, by structural recursion. -/
def eqN : TreeN → TreeN → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | _ :: m, _ :: n => eqN m n

theorem eqN_iff : (m n : TreeN) → (eqN m n = true ↔ m = n)
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | c :: m, d :: n => by
    show eqN m n = true ↔ _
    rw [eqN_iff m n]
    constructor
    · intro e
      rw [e, UnitChild.eq c d]
    · intro e
      injection e

theorem eqN_false_of_ne {m n : TreeN} (h : m ≠ n) : eqN m n = false := by
  cases e : eqN m n with
  | false => rfl
  | true => exact absurd ((eqN_iff m n).mp e) h

/-- Boolean test: the boundary has exactly one selected vertex. -/
def singletonB (B : LV b → Bool) : Bool :=
  match B LV.center with
  | true => !(anyC b (leafSel B))
  | false => eqN (cnt b (leafSel B)) TreeN.one

/-- The number of selected local vertices. -/
def cntV (B : LV b → Bool) : TreeN :=
  (match B LV.center with
   | true => TreeN.one
   | false => TreeN.zero) + cnt b (leafSel B)

theorem not_true_iff (x : Bool) : (!x) = true ↔ x = false := by
  cases x
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- `singletonB` means exactly one selected local vertex. -/
theorem singletonB_iff (B : LV b → Bool) : singletonB B = true ↔ cntV B = TreeN.one := by
  unfold singletonB cntV
  cases h : B LV.center with
  | true =>
    show (!(anyC b (leafSel B))) = true ↔ TreeN.one + cnt b (leafSel B) = TreeN.one
    rw [not_true_iff, anyC_false_iff, ← cnt_eq_zero_iff]
    constructor
    · intro e
      rw [e]
      rfl
    · intro e
      exact TreeN.succ_injective e
  | false =>
    show _ ↔ TreeN.zero + cnt b (leafSel B) = TreeN.one
    rw [TreeN.zero_add]
    exact eqN_iff _ _

theorem isZeroOp_dtnMat_iff (B : LV b → Bool) : IsZeroOp (dtnMat B) ↔ IsZeroOp (nf B) :=
  ⟨fun h u w => by rw [← dtnMat_eq_nf]; exact h u w,
   fun h u w => by rw [dtnMat_eq_nf]; exact h u w⟩

/-- **Zero operators are exactly the singleton boundaries.** -/
theorem dtnMat_zero_iff {B : LV b → Bool} (hB : BNonempty B) :
    IsZeroOp (dtnMat B) ↔ singletonB B = true := by
  rw [isZeroOp_dtnMat_iff]
  unfold singletonB
  cases hc : B LV.center with
  | true =>
    rw [nf_retained hc]
    show _ ↔ (!(anyC b (leafSel B))) = true
    rw [not_true_iff, anyC_false_iff]
    exact respR_zero_iff _
  | false =>
    rw [nf_eliminated hc, respP_zero_iff (leafSel_nonempty hB hc)]
    exact (eqN_iff _ _).symm

/-- Operator equality of boundaries. -/
def OpEq (B B' : LV b → Bool) : Prop := ∀ u w, dtnMat B u w = dtnMat B' u w

theorem boundary_ext {B B' : LV b → Bool} (hc : B LV.center = B' LV.center)
    (hl : ∀ i, B (LV.leaf i) = B' (LV.leaf i)) : B = B' := funext fun x => by
  cases x with
  | center => exact hc
  | leaf i => exact hl i

theorem opEq_nf {B B' : LV b → Bool} (h : OpEq B B') (u w : LV b) : nf B u w = nf B' u w := by
  rw [← dtnMat_eq_nf, ← dtnMat_eq_nf]
  exact h u w

/-- **Exact classification of operator equality.** -/
theorem dtnMat_eq_iff {B B' : LV b → Bool} (hB : BNonempty B) (hB' : BNonempty B') :
    OpEq B B' ↔ (B = B' ∨ (singletonB B = true ∧ singletonB B' = true)) := by
  constructor
  · intro h
    cases hs : singletonB B with
    | true =>
      have hz := (dtnMat_zero_iff hB).mpr hs
      refine Or.inr ⟨rfl, (dtnMat_zero_iff hB').mp fun u w => ?_⟩
      rw [← h u w]
      exact hz u w
    | false =>
      have hnz : ¬ IsZeroOp (nf B) := fun hz =>
        absurd ((dtnMat_zero_iff hB).mp ((isZeroOp_dtnMat_iff B).mpr hz)) (by rw [hs]; exact fun e => (nomatch e))
      have hnz' : ¬ IsZeroOp (nf B') := fun hz => hnz fun u w => by rw [opEq_nf h u w]; exact hz u w
      have hn := opEq_nf h
      refine Or.inl ?_
      cases hc : B LV.center with
      | true =>
        cases hc' : B' LV.center with
        | true =>
          rw [nf_retained hc, nf_retained hc'] at hn
          refine boundary_ext (by rw [hc, hc']) fun i => ?_
          have e : -ind (K := QStar) (B (LV.leaf i)) = -ind (B' (LV.leaf i)) := hn LV.center (LV.leaf i)
          apply ind_injective
          rw [← neg_neg (ind (K := QStar) (B (LV.leaf i))), e, neg_neg]
        | false =>
          exfalso
          rw [nf_retained hc, nf_eliminated hc'] at hn
          apply hnz
          rw [nf_retained hc]
          exact (respR_zero_iff _).mpr fun i => ind_injective (neg_eq_zero' (by
            have e : -ind (K := QStar) (B (LV.leaf i)) = respP (leafSel B') LV.center (LV.leaf i) :=
              hn LV.center (LV.leaf i)
            rw [respP_center_row] at e
            exact e))
      | false =>
        cases hc' : B' LV.center with
        | true =>
          exfalso
          rw [nf_eliminated hc, nf_retained hc'] at hn
          apply hnz'
          rw [nf_retained hc']
          exact (respR_zero_iff _).mpr fun i => ind_injective (neg_eq_zero' (by
            have e : respP (leafSel B) LV.center (LV.leaf i) = -ind (K := QStar) (B' (LV.leaf i)) :=
              hn LV.center (LV.leaf i)
            rw [respP_center_row] at e
            exact e.symm))
        | false =>
          rw [nf_eliminated hc] at hnz
          rw [nf_eliminated hc'] at hnz'
          rw [nf_eliminated hc, nf_eliminated hc'] at hn
          have hA := leafSel_nonempty hB hc
          have hA' := leafSel_nonempty hB' hc'
          have h1 : cnt b (leafSel B) ≠ TreeN.one := fun e => hnz ((respP_zero_iff hA).mpr e)
          have h1' : cnt b (leafSel B') ≠ TreeN.one := fun e => hnz' ((respP_zero_iff hA').mpr e)
          have key : ∀ (X Y : Child b → Bool), cnt b X ≠ TreeN.one → cnt b Y ≠ TreeN.one →
              (∀ u w, respP X u w = respP Y u w) → ∀ i, X i = true → Y i = true := by
            intro X Y hX hY hXY i hi
            cases hYi : Y i with
            | true => rfl
            | false =>
              exfalso
              apply respP_diag_ne_zero hi hX
              rw [hXY, respP_absent hYi]
          refine boundary_ext (by rw [hc, hc']) fun i => ?_
          cases hi : B (LV.leaf i) with
          | true => exact (key _ _ h1 h1' hn i hi).symm
          | false =>
            cases hi' : B' (LV.leaf i) with
            | false => rfl
            | true =>
              have := key _ _ h1' h1 (fun u w => (hn u w).symm) i hi'
              exact absurd this (by
                show leafSel B i ≠ true
                exact fun e => by
                  have e2 : B (LV.leaf i) = true := e
                  rw [hi] at e2
                  exact (nomatch e2))
  · intro h
    cases h with
    | inl e => intro u w; rw [e]
    | inr hs =>
      intro u w
      rw [(dtnMat_zero_iff hB).mpr hs.1 u w, (dtnMat_zero_iff hB').mpr hs.2 u w]

/-! ## Structural lists and counting -/

/-- Number of entries satisfying a Boolean test. -/
def countP {α : Type} (p : α → Bool) : List α → TreeN
  | [] => TreeN.zero
  | x :: l =>
    match p x with
    | true => TreeN.succ (countP p l)
    | false => countP p l

/-- Filtering by a Boolean test. -/
def filterL {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: l =>
    match p x with
    | true => x :: filterL p l
    | false => filterL p l

namespace SComplex

theorem filterL_cons_true {α : Type} {p : α → Bool} {a : α} (l : List α) (h : p a = true) :
    filterL p (a :: l) = a :: filterL p l := by
  show (match p a with | true => a :: filterL p l | false => filterL p l) = _
  rw [h]

theorem filterL_cons_false {α : Type} {p : α → Bool} {a : α} (l : List α) (h : p a = false) :
    filterL p (a :: l) = filterL p l := by
  show (match p a with | true => a :: filterL p l | false => filterL p l) = _
  rw [h]

end SComplex

/-- Pairwise relation along a list. -/
def PairwiseL {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | x :: l => (∀ y, InL y l → R x y) ∧ PairwiseL R l

/-- Powers of two, `2^n`, by structural recursion. -/
def pow2 : TreeN → TreeN
  | [] => TreeN.one
  | _ :: n => pow2 n + pow2 n

section Lists

variable {α β : Type}

theorem countL_appL (l m : List α) : countL (appL l m) = countL l + countL m := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show TreeN.succ (countL (appL l m)) = TreeN.succ (countL l) + countL m
    rw [ih, TreeN.succ_add]

theorem countL_mapL (f : α → β) (l : List α) : countL (mapL f l) = countL l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg TreeN.succ ih

theorem countP_appL (p : α → Bool) (l m : List α) :
    countP p (appL l m) = countP p l + countP p m := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show (match p x with | true => _ | false => _) = (match p x with | true => _ | false => _) + _
    cases p x with
    | true =>
      show TreeN.succ (countP p (appL l m)) = TreeN.succ (countP p l) + countP p m
      rw [ih, TreeN.succ_add]
    | false => exact ih

theorem countP_mapL (p : β → Bool) (f : α → β) (l : List α) :
    countP p (mapL f l) = countP (fun x => p (f x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show (match p (f x) with | true => _ | false => _) = (match p (f x) with | true => _ | false => _)
    cases p (f x) with
    | true => exact congrArg TreeN.succ ih
    | false => exact ih

theorem countP_congr {p q : α → Bool} (h : ∀ x, p x = q x) (l : List α) :
    countP p l = countP q l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show (match p x with | true => _ | false => _) = (match q x with | true => _ | false => _)
    rw [h x]
    cases q x with
    | true => exact congrArg TreeN.succ ih
    | false => exact ih

theorem countP_false (l : List α) : countP (fun _ => false) l = TreeN.zero := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

theorem countP_true (l : List α) : countP (fun _ => true) l = countL l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg TreeN.succ ih

theorem countP_add_not (p : α → Bool) (l : List α) :
    countP p l + countP (fun x => !p x) l = countL l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show (match p x with | true => _ | false => _) + (match !p x with | true => _ | false => _) = _
    cases p x with
    | true =>
      show TreeN.succ (countP p l) + countP (fun x => !p x) l = TreeN.succ (countL l)
      rw [TreeN.succ_add, ih]
    | false =>
      show countP p l + TreeN.succ (countP (fun x => !p x) l) = TreeN.succ (countL l)
      rw [TreeN.add_succ, ih]

theorem countL_filterL (p : α → Bool) (l : List α) : countL (filterL p l) = countP p l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show countL (match p x with | true => _ | false => _) = (match p x with | true => _ | false => _)
    cases p x with
    | true => exact congrArg TreeN.succ ih
    | false => exact ih

theorem countP_filterL (p q : α → Bool) (l : List α) :
    countP q (filterL p l) = countP (fun x => p x && q x) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show countP q (match p x with | true => _ | false => _) =
      (match p x && q x with | true => _ | false => _)
    cases p x with
    | true =>
      show (match q x with | true => _ | false => _) = (match q x with | true => _ | false => _)
      cases q x with
      | true => exact congrArg TreeN.succ ih
      | false => exact ih
    | false => exact ih

theorem inL_filterL_iff (p : α → Bool) (x : α) (l : List α) :
    InL x (filterL p l) ↔ InL x l ∧ p x = true := by
  induction l with
  | nil => exact ⟨fun h => h.elim, fun h => h.1.elim⟩
  | cons y l ih =>
    show InL x (match p y with | true => _ | false => _) ↔ _
    cases hy : p y with
    | true =>
      constructor
      · intro h
        cases h with
        | inl e => rw [e]; exact ⟨Or.inl rfl, hy⟩
        | inr h => exact ⟨Or.inr (ih.mp h).1, (ih.mp h).2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl e => exact Or.inl e
        | inr h => exact Or.inr (ih.mpr ⟨h, h2⟩)
    | false =>
      constructor
      · intro h
        exact ⟨Or.inr (ih.mp h).1, (ih.mp h).2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl e => rw [e, hy] at h2; exact (nomatch h2)
        | inr h => exact ih.mpr ⟨h, h2⟩

theorem nodup_filterL (p : α → Bool) {l : List α} (h : NodupL l) : NodupL (filterL p l) := by
  induction l with
  | nil => trivial
  | cons y l ih =>
    show NodupL (match p y with | true => _ | false => _)
    cases p y with
    | true => exact ⟨fun hy => h.1 ((inL_filterL_iff p y l).mp hy).1, ih h.2⟩
    | false => exact ih h.2

theorem nodup_appL {l m : List α} (hl : NodupL l) (hm : NodupL m)
    (hd : ∀ x, InL x l → ¬ InL x m) : NodupL (appL l m) := by
  induction l with
  | nil => exact hm
  | cons y l ih =>
    refine ⟨fun hy => ?_, ih hl.2 (fun x hx => hd x (Or.inr hx))⟩
    cases inL_appL_cases hy with
    | inl h => exact hl.1 h
    | inr h => exact hd y (Or.inl rfl) h
where
  inL_appL_cases {a : α} : {l m : List α} → InL a (appL l m) → InL a l ∨ InL a m
    | [], _, h => Or.inr h
    | _ :: _, _, h =>
      match h with
      | Or.inl e => Or.inl (Or.inl e)
      | Or.inr h => match inL_appL_cases h with
        | Or.inl h' => Or.inl (Or.inr h')
        | Or.inr h' => Or.inr h'

theorem pairwise_of_nodup {R : α → α → Prop} {l : List α} (hl : NodupL l)
    (hR : ∀ x y, InL x l → InL y l → x ≠ y → R x y) : PairwiseL R l := by
  induction l with
  | nil => trivial
  | cons z l ih =>
    refine ⟨fun y hy => hR z y (Or.inl rfl) (Or.inr hy) (fun e => hl.1 (by rw [e]; exact hy)), ?_⟩
    exact ih hl.2 (fun x y hx hy => hR x y (Or.inr hx) (Or.inr hy))

end Lists

/-! ## Enumeration of child selections -/

/-- Extend a selection of `Child b` to `Child (c :: b)` by a value for the new last child. -/
def extF (c : UnitChild) {b : TreeN} (v : Bool) (S : Child b → Bool) : Child (c :: b) → Bool :=
  fun x => match TreeN.decLT x.idx b with
    | isTrue h => S ⟨x.idx, h⟩
    | isFalse _ => v

theorem extF_incl (c : UnitChild) (v : Bool) (S : Child b → Bool) (y : Child b) :
    extF c v S (Child.incl c y) = S y := by
  unfold extF
  cases TreeN.decLT (Child.incl c y).idx b with
  | isTrue h => rfl
  | isFalse h => exact absurd y.lt h

theorem extF_last (c : UnitChild) (v : Bool) (S : Child b → Bool) :
    extF c v S (Child.last c b) = v := by
  unfold extF
  cases TreeN.decLT (Child.last c b).idx b with
  | isTrue h => exact absurd h (TreeN.lt_irrefl b)
  | isFalse h => rfl

theorem extF_eta (c : UnitChild) (T : Child (c :: b) → Bool) :
    extF c (T (Child.last c b)) (fun y => T (Child.incl c y)) = T := funext fun x =>
  match Child.decomp c x with
  | Child.Decomp.old y e => by rw [e, extF_incl]
  | Child.Decomp.new e => by rw [e, extF_last]

theorem extF_inj {c : UnitChild} {v v' : Bool} {S S' : Child b → Bool}
    (h : extF c v S = extF c v' S') : v = v' ∧ S = S' := by
  refine ⟨?_, funext fun y => ?_⟩
  · have e : extF c v S (Child.last c b) = extF c v' S' (Child.last c b) := by rw [h]
    rw [extF_last, extF_last] at e
    exact e
  · have e : extF c v S (Child.incl c y) = extF c v' S' (Child.incl c y) := by rw [h]
    rw [extF_incl, extF_incl] at e
    exact e

/-- All selections of children, as an explicit list. -/
def subsetsC : (b : TreeN) → List (Child b → Bool)
  | [] => [fun _ => false]
  | c :: b => appL (mapL (extF c false) (subsetsC b)) (mapL (extF c true) (subsetsC b))

theorem mem_subsetsC : (b : TreeN) → (S : Child b → Bool) → InL S (subsetsC b)
  | [], S => Or.inl (funext fun x => (Child.zero_empty x).elim)
  | c :: b, S => by
    rw [← extF_eta c S]
    cases S (Child.last c b) with
    | false => exact inL_appL_left _ (inL_mapL _ (mem_subsetsC b _))
    | true => exact inL_appL_right _ (inL_mapL _ (mem_subsetsC b _))

theorem nodup_subsetsC : (b : TreeN) → NodupL (subsetsC b)
  | [] => ⟨fun h => h, trivial⟩
  | c :: b => by
    apply nodup_appL
    · exact nodup_mapL_inj _ (fun _ _ h => (extF_inj h).2) _ (nodup_subsetsC b)
    · exact nodup_mapL_inj _ (fun _ _ h => (extF_inj h).2) _ (nodup_subsetsC b)
    · intro x hx hx'
      obtain ⟨S, _, e⟩ := inL_mapL_inv hx
      obtain ⟨S', _, e'⟩ := inL_mapL_inv hx'
      rw [e] at e'
      exact (nomatch (extF_inj e').1)

theorem countL_subsetsC : (b : TreeN) → countL (subsetsC b) = pow2 b
  | [] => rfl
  | c :: b => by
    show countL (appL _ _) = pow2 b + pow2 b
    rw [countL_appL, countL_mapL, countL_mapL, countL_subsetsC b]

theorem anyC_extF (c : UnitChild) (v : Bool) (S : Child b → Bool) :
    anyC (c :: b) (extF c v S) = (anyC b S || v) := by
  show (anyC b (fun i => extF c v S (Child.incl c i)) || extF c v S (Child.last c b)) = _
  rw [extF_last]
  have e : (fun i => extF c v S (Child.incl c i)) = S := funext fun i => extF_incl c v S i
  rw [e]

theorem cnt_extF (c : UnitChild) (v : Bool) (S : Child b → Bool) :
    cnt (c :: b) (extF c v S) = cnt b S + (match v with | true => TreeN.one | false => TreeN.zero) := by
  show cnt b (fun i => extF c v S (Child.incl c i)) + (match extF c v S (Child.last c b) with
    | true => TreeN.one | false => TreeN.zero) = _
  rw [extF_last]
  have e : (fun i => extF c v S (Child.incl c i)) = S := funext fun i => extF_incl c v S i
  rw [e]

/-- Emptiness test. -/
def emptyS (S : Child b → Bool) : Bool := !(anyC b S)

/-- Exactly-one test. -/
def oneS (S : Child b → Bool) : Bool := eqN (cnt b S) TreeN.one

theorem emptyS_extF_false (c : UnitChild) (S : Child b → Bool) :
    emptyS (extF c false S) = emptyS S := by
  unfold emptyS
  rw [anyC_extF]
  cases anyC b S <;> rfl

theorem emptyS_extF_true (c : UnitChild) (S : Child b → Bool) : emptyS (extF c true S) = false := by
  unfold emptyS
  rw [anyC_extF]
  cases anyC b S <;> rfl

theorem countP_emptyS : (b : TreeN) → countP emptyS (subsetsC b) = TreeN.one
  | [] => rfl
  | c :: b => by
    show countP emptyS (appL _ _) = _
    rw [countP_appL, countP_mapL, countP_mapL, countP_congr (emptyS_extF_false c),
      countP_congr (emptyS_extF_true c), countP_false, countP_emptyS b]
    rfl

theorem oneS_eq_emptyS_of_extF_true (c : UnitChild) (S : Child b → Bool) :
    oneS (extF c true S) = emptyS S := by
  unfold oneS emptyS
  rw [cnt_extF]
  show eqN (cnt b S + TreeN.one) TreeN.one = _
  rw [TreeN.add_one]
  show eqN (cnt b S) TreeN.zero = _
  cases h : anyC b S with
  | true =>
    obtain ⟨i, hi⟩ := (anyC_true_iff b S).mp h
    apply eqN_false_of_ne
    intro e
    have e2 := (cnt_eq_zero_iff b S).mp e i
    rw [hi] at e2
    exact (nomatch e2)
  | false =>
    have e0 := (cnt_eq_zero_iff b S).mpr ((anyC_false_iff b S).mp h)
    rw [e0]
    rfl

theorem oneS_extF_false (c : UnitChild) (S : Child b → Bool) : oneS (extF c false S) = oneS S := by
  unfold oneS
  rw [cnt_extF]
  show eqN (cnt b S + TreeN.zero) TreeN.one = _
  rw [TreeN.add_zero]

theorem countP_oneS : (b : TreeN) → countP oneS (subsetsC b) = b
  | [] => rfl
  | c :: b => by
    show countP oneS (appL _ _) = _
    rw [countP_appL, countP_mapL, countP_mapL, countP_congr (oneS_extF_false c),
      countP_congr (oneS_eq_emptyS_of_extF_true c), countP_oneS b, countP_emptyS b,
      TreeN.add_one, UnaryPath.cons_eq_extend]

/-! ## Enumeration of boundaries -/

/-- The boundary with center flag `v` and retained children `S`. -/
def cfg (v : Bool) (S : Child b → Bool) : LV b → Bool
  | LV.center => v
  | LV.leaf i => S i

theorem cfg_eta (B : LV b → Bool) : cfg (B LV.center) (leafSel B) = B :=
  boundary_ext rfl fun _ => rfl

/-- All boundaries (including the empty one). -/
def configsAll (b : TreeN) : List (LV b → Bool) :=
  appL (mapL (cfg true) (subsetsC b)) (mapL (cfg false) (subsetsC b))

/-- Boolean nonemptiness. -/
def nonemptyB (B : LV b → Bool) : Bool := B LV.center || anyC b (leafSel B)

theorem nonemptyB_iff (B : LV b → Bool) : nonemptyB B = true ↔ BNonempty B := by
  unfold nonemptyB
  constructor
  · intro h
    cases hc : B LV.center with
    | true => exact ⟨LV.center, hc⟩
    | false =>
      rw [hc] at h
      obtain ⟨i, hi⟩ := (anyC_true_iff b _).mp h
      exact ⟨LV.leaf i, hi⟩
  · intro ⟨x, hx⟩
    cases x with
    | center => rw [hx]; rfl
    | leaf i =>
      rw [(anyC_true_iff b (leafSel B)).mpr ⟨i, hx⟩]
      cases B LV.center <;> rfl

/-- **The nonempty boundaries**, as an explicit list. -/
def configs (b : TreeN) : List (LV b → Bool) := filterL nonemptyB (configsAll b)

theorem cfg_inj {v v' : Bool} {S S' : Child b → Bool} (h : cfg v S = cfg v' S') :
    v = v' ∧ S = S' :=
  ⟨congrArg (fun B => B LV.center) h, funext fun i => congrArg (fun B => B (LV.leaf i)) h⟩

theorem mem_configsAll (B : LV b → Bool) : InL B (configsAll b) := by
  rw [← cfg_eta B]
  unfold configsAll
  cases B LV.center with
  | true => exact inL_appL_left _ (inL_mapL _ (mem_subsetsC b _))
  | false => exact inL_appL_right _ (inL_mapL _ (mem_subsetsC b _))

theorem nodup_configsAll (b : TreeN) : NodupL (configsAll b) := by
  apply nodup_appL
  · exact nodup_mapL_inj _ (fun _ _ h => (cfg_inj h).2) _ (nodup_subsetsC b)
  · exact nodup_mapL_inj _ (fun _ _ h => (cfg_inj h).2) _ (nodup_subsetsC b)
  · intro x hx hx'
    obtain ⟨S, _, e⟩ := inL_mapL_inv hx
    obtain ⟨S', _, e'⟩ := inL_mapL_inv hx'
    rw [e] at e'
    exact (nomatch (cfg_inj e').1)

/-- **Completeness and soundness** of the enumeration of nonempty boundaries. -/
theorem mem_configs (B : LV b → Bool) : InL B (configs b) ↔ BNonempty B := by
  unfold configs
  rw [inL_filterL_iff, nonemptyB_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_configsAll B, h⟩⟩

/-- No repetitions. -/
theorem nodup_configs (b : TreeN) : NodupL (configs b) := nodup_filterL _ (nodup_configsAll b)

theorem nonemptyB_cfg_true (S : Child b → Bool) : nonemptyB (cfg true S) = true := rfl

theorem not_nonemptyB_cfg_false (S : Child b → Bool) :
    (!nonemptyB (cfg false S)) = emptyS S := rfl

/-- **`2^(b+1) − 1` nonempty configurations**: `countL (configs b) + 1 = 2^(b+1)`. -/
theorem configs_count (b : TreeN) : countL (configs b) + TreeN.one = pow2 (TreeN.succ b) := by
  have hall : countL (configsAll b) = pow2 (TreeN.succ b) := by
    unfold configsAll
    rw [countL_appL, countL_mapL, countL_mapL, countL_subsetsC]
    rfl
  have hnot : countP (fun B => !nonemptyB B) (configsAll b) = TreeN.one := by
    have h1 : countP (fun S => !nonemptyB (cfg true S)) (subsetsC b) = TreeN.zero :=
      (countP_congr (q := fun _ => false) (fun _ => rfl) _).trans (countP_false _)
    have h2 : countP (fun S => !nonemptyB (cfg false S)) (subsetsC b) = TreeN.one :=
      (countP_congr (fun S => not_nonemptyB_cfg_false S) _).trans (countP_emptyS b)
    unfold configsAll
    rw [countP_appL, countP_mapL, countP_mapL, h1, h2]
    rfl
  unfold configs
  rw [countL_filterL, ← hnot, countP_add_not, hall]

theorem singletonB_cfg_true (S : Child b → Bool) : singletonB (cfg true S) = emptyS S := rfl

theorem singletonB_cfg_false (S : Child b → Bool) : singletonB (cfg false S) = oneS S := rfl

theorem singletonB_nonempty (B : LV b → Bool) : (nonemptyB B && singletonB B) = singletonB B := by
  rw [← cfg_eta B]
  cases B LV.center with
  | true => rfl
  | false =>
    rw [singletonB_cfg_false]
    show ((false || anyC b (leafSel B)) && oneS (leafSel B)) = oneS (leafSel B)
    unfold oneS
    cases h : anyC b (leafSel B) with
    | true => rfl
    | false =>
      have e0 := (cnt_eq_zero_iff b _).mpr ((anyC_false_iff b _).mp h)
      rw [e0]
      rfl

/-- **Exactly `b + 1` singleton configurations.** -/
theorem singletons_count (b : TreeN) : countP singletonB (configs b) = TreeN.succ b := by
  unfold configs
  rw [countP_filterL, countP_congr singletonB_nonempty]
  unfold configsAll
  rw [countP_appL, countP_mapL, countP_mapL, countP_congr singletonB_cfg_true,
    countP_congr singletonB_cfg_false, countP_emptyS, countP_oneS]
  rfl

/-! ## Distinct operators: a complete system of representatives -/

/-- The zero-operator representative (center only) followed by all non-singleton nonempty
boundaries. -/
def reps (b : TreeN) : List (LV b → Bool) :=
  cfg true (fun _ => false) :: filterL (fun B => !singletonB B) (configs b)

theorem center_only_nonempty : BNonempty (cfg (b := b) true (fun _ => false)) := ⟨LV.center, rfl⟩

theorem center_only_singleton : singletonB (cfg (b := b) true (fun _ => false)) = true := by
  rw [singletonB_cfg_true]
  unfold emptyS
  rw [(anyC_false_iff b _).mpr (fun _ => rfl)]
  rfl

theorem mem_reps_nonempty {R : LV b → Bool} (h : InL R (reps b)) : BNonempty R := by
  cases h with
  | inl e => rw [e]; exact center_only_nonempty
  | inr h => exact (mem_configs R).mp ((inL_filterL_iff _ R _).mp h).1

/-- **Every nonempty boundary has the operator of some representative.** -/
theorem reps_cover {B : LV b → Bool} (hB : BNonempty B) : ∃ R, InL R (reps b) ∧ OpEq B R := by
  cases hs : singletonB B with
  | true =>
    refine ⟨cfg true (fun _ => false), Or.inl rfl, ?_⟩
    exact (dtnMat_eq_iff hB center_only_nonempty).mpr (Or.inr ⟨hs, center_only_singleton⟩)
  | false =>
    refine ⟨B, Or.inr ((inL_filterL_iff _ B _).mpr ⟨(mem_configs B).mpr hB, by rw [hs]; rfl⟩), ?_⟩
    intro u w
    rfl

/-- **The representatives have pairwise distinct operators.** -/
theorem reps_distinct (b : TreeN) : PairwiseL (fun X Y => ¬ OpEq X Y) (reps b) := by
  refine ⟨fun y hy hxy => ?_, ?_⟩
  · obtain ⟨hy1, hy2⟩ := (inL_filterL_iff _ y _).mp hy
    have hyn := (mem_configs y).mp hy1
    cases (dtnMat_eq_iff center_only_nonempty hyn).mp hxy with
    | inl e =>
      rw [← e, center_only_singleton] at hy2
      exact (nomatch hy2)
    | inr h =>
      rw [h.2] at hy2
      exact (nomatch hy2)
  · apply pairwise_of_nodup (nodup_filterL _ (nodup_configs b))
    intro x y hx hy hne hxy
    obtain ⟨hx1, hx2⟩ := (inL_filterL_iff _ x _).mp hx
    obtain ⟨hy1, _⟩ := (inL_filterL_iff _ y _).mp hy
    cases (dtnMat_eq_iff ((mem_configs x).mp hx1) ((mem_configs y).mp hy1)).mp hxy with
    | inl e => exact hne e
    | inr h =>
      rw [h.1] at hx2
      exact (nomatch hx2)

/-- **`2^(b+1) − b − 1` distinct operators**: `countL (reps b) + (b + 1) = 2^(b+1)`. -/
theorem reps_count (b : TreeN) : countL (reps b) + TreeN.succ b = pow2 (TreeN.succ b) := by
  have h1 := singletons_count b
  have h2 := countP_add_not singletonB (configs b)
  have h3 := configs_count b
  show TreeN.succ (countL (filterL _ (configs b))) + TreeN.succ b = _
  rw [countL_filterL, ← h3, ← h1, ← h2, TreeN.succ_add, TreeN.add_one,
    TreeN.add_comm (countP (fun B => !singletonB B) (configs b))]

end LocalStar
end
