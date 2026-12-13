module

public import LocalStar.LocalHistory
public import LocalStar.PermutationClassification
public import LocalStar.TreeSchur

@[expose] public section

/-!
# Task 11 — one-child-at-a-time histories and the complete four-child classification

A **selection order** is a duplicate-free list `R` of children, stored latest first
(`R = [c_m, …, c_1]`: `c_1` was selected first).  It determines the strict single-step history

`ordHist v R : ∅ → {c_1} → {c_1, c_2} → ⋯ → {c_1, …, c_m}`

(`singleSteps_iff_ord`: every strict single-step history starting from `∅` is of this form).

**Entry formula** (`ordSigma_leaf`): for every arity,
`Σ_C(R)(e_a, e_d) = [d before a] − [a before d]`.
Consequently (`ordSigma_injective`) **`Σ_C` is a complete invariant of single-step histories with
a common endpoint**: two orders of the same selection have equal `Σ_C` iff they are equal.  The
last commutator only sees the last selected child: `C_last(R) = σ_{c_m} ∧ σ_{A_m}`
(`ordLast_wedge`), so it separates exactly the last children.

**`b = 4`** (`orders4_*`): the 24 complete orders are enumerated, shown pairwise distinct and
exhaustive (`orders4_count`, `orders4_valid`, `orders4_distinct`, `orders4_complete`).  On them:
* exact labelled equality: 24 classes;
* child-permutation equivalence: one class (`orders4_perm`);
* final response: one class (`R_{all}`);
* ordered commutator data / `Σ_C`: 24 classes (`orders4_sigma_iff`);
* last commutator: 4 classes (by last child), each of size 6 (`orders4_last_iff`,
  `orders4_last_class_size`).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! ## Selection orders -/

/-- `A ∪ {c}`. -/
def addSel (A : Sel b) (c : Child b) : Sel b := fun l => A l || single c l

/-- The selection of an order (its underlying set). -/
def ordSel : List (Child b) → Sel b
  | [] => emptySel
  | c :: R => addSel (ordSel R) c

/-- The earlier stages of an order. -/
def ordStages : List (Child b) → List (Sel b)
  | [] => []
  | _ :: R => ordSel R :: ordStages R

/-- The strict single-step history of an order. -/
def ordHist (v : Word (Child b)) (R : List (Child b)) : LocalHistory b := ⟨v, ordSel R, ordStages R⟩

theorem ordSel_true_iff : (R : List (Child b)) → (l : Child b) → (ordSel R l = true ↔ InL l R)
  | [], _ => ⟨(fun h => nomatch (show false = true from h)), fun h => h.elim⟩
  | c :: R, l => by
    show (ordSel R l || single c l) = true ↔ (l = c ∨ InL l R)
    constructor
    · intro h
      cases hs : single c l with
      | true => exact Or.inl (single_true hs)
      | false =>
        rw [hs] at h
        have h' : ordSel R l = true := by cases hx : ordSel R l <;> rw [hx] at h <;> first | rfl | exact nomatch h
        exact Or.inr ((ordSel_true_iff R l).mp h')
    · intro h
      cases h with
      | inl e => rw [e, single_self]; cases ordSel R c <;> rfl
      | inr h => rw [(ordSel_true_iff R l).mpr h]; rfl

theorem ordSel_false_of_not {R : List (Child b)} {l : Child b} (h : ¬ InL l R) : ordSel R l = false := by
  cases hx : ordSel R l with
  | false => rfl
  | true => exact absurd ((ordSel_true_iff R l).mp hx) h

theorem ordSel_mono (c : Child b) (R : List (Child b)) (l : Child b) (h : ordSel R l = true) :
    ordSel (c :: R) l = true := by
  show (ordSel R l || single c l) = true
  rw [h]
  rfl

/-- `x` was selected before `y` in the order. -/
def bef : List (Child b) → Child b → Child b → Bool
  | [], _, _ => false
  | c :: R, x, y => (single c y && ordSel R x) || bef R x y

theorem bef_mem : (R : List (Child b)) → (x y : Child b) → bef R x y = true →
    ordSel R x = true ∧ ordSel R y = true
  | [], _, _, h => nomatch (show false = true from h)
  | c :: R, x, y, h => by
    have h' : ((single c y && ordSel R x) || bef R x y) = true := h
    cases hb : bef R x y with
    | true =>
      obtain ⟨h1, h2⟩ := bef_mem R x y hb
      exact ⟨ordSel_mono c R x h1, ordSel_mono c R y h2⟩
    | false =>
      rw [hb] at h'
      cases hs : single c y with
      | false => rw [hs] at h'; exact nomatch h'
      | true =>
        rw [hs] at h'
        have hx : ordSel R x = true := by cases hx : ordSel R x <;> rw [hx] at h' <;> first | rfl | exact nomatch h'
        refine ⟨ordSel_mono c R x hx, ?_⟩
        show (ordSel R y || single c y) = true
        rw [hs]
        cases ordSel R y <;> rfl

theorem single_false_of_mem {c l : Child b} {R : List (Child b)} (hc : ¬ InL c R)
    (hl : ordSel R l = true) : single c l = false :=
  single_ne fun e => hc (e ▸ (ordSel_true_iff R l).mp hl)

/-- Antisymmetry of the order relation. -/
theorem bef_antisymm : (R : List (Child b)) → NodupL R → (x y : Child b) → bef R x y = true →
    bef R y x = false
  | [], _, _, _, _ => rfl
  | c :: R, hR, x, y, h => by
    have hxy := bef_mem (c :: R) x y h
    show ((single c x && ordSel R y) || bef R y x) = false
    have h' : ((single c y && ordSel R x) || bef R x y) = true := h
    cases hb : bef R x y with
    | true =>
      rw [bef_antisymm R hR.2 x y hb]
      have hx : ordSel R x = true := (bef_mem R x y hb).1
      have hy : ordSel R y = true := (bef_mem R x y hb).2
      rw [single_false_of_mem hR.1 hx]
      rfl
    | false =>
      rw [hb] at h'
      cases hs : single c y with
      | false => rw [hs] at h'; exact nomatch h'
      | true =>
        have hyc : y = c := single_true hs
        have hRy : ordSel R y = false := by rw [hyc]; exact ordSel_false_of_not hR.1
        have hbyx : bef R y x = false := by
          cases e : bef R y x with
          | false => rfl
          | true => rw [(bef_mem R y x e).1] at hRy; exact nomatch hRy
        rw [hRy, hbyx]
        cases single c x <;> rfl

/-! ## The entry formula for `Σ_C` -/

theorem step_aux (x p y q : QStar) : (x + p) * y + -(x * (y + q)) = p * y + -(x * q) := by
  rw [right_distrib, left_distrib, neg_add, add_assoc, add_left_comm (p * y), ← add_assoc,
    add_neg_cancel, zero_add]

theorem ind_addSel {R : List (Child b)} {c : Child b} (hc : ¬ InL c R) (l : Child b) :
    ind (K := QStar) (addSel (ordSel R) c l) = ind (ordSel R l) + ind (single c l) :=
  ind_or_disj fun h => single_false_of_mem hc h

/-- **Entry formula**: `Σ_C(R)(e_a, e_d) = [d before a] − [a before d]`. -/
theorem ordSigma_leaf : (R : List (Child b)) → NodupL R → (a d : Child b) →
    sigmaC respR (ordSel R) (ordStages R) (LV.leaf a) (LV.leaf d) =
      ind (bef R d a) + -ind (bef R a d)
  | [], _, _, _ => (add_neg_cancel _).symm
  | c :: R, hR, a, d => by
    show comm (respR (addSel (ordSel R) c)) (respR (ordSel R)) (LV.leaf a) (LV.leaf d) +
      sigmaC respR (ordSel R) (ordStages R) (LV.leaf a) (LV.leaf d) =
      ind ((single c a && ordSel R d) || bef R d a) + -ind ((single c d && ordSel R a) || bef R a d)
    rw [ordSigma_leaf R hR.2 a d, comm_respR_wedge]
    show ind (addSel (ordSel R) c a) * ind (ordSel R d) +
      -(ind (ordSel R a) * ind (addSel (ordSel R) c d)) + _ = _
    have hd1 : (single c a && ordSel R d) = true → bef R d a = false := fun h => by
      cases hs : single c a with
      | false => rw [hs] at h; exact nomatch h
      | true =>
        cases e : bef R d a with
        | false => rfl
        | true =>
          have := (bef_mem R d a e).2
          rw [single_true hs] at this
          exact absurd ((ordSel_true_iff R c).mp this) hR.1
    have hd2 : (single c d && ordSel R a) = true → bef R a d = false := fun h => by
      cases hs : single c d with
      | false => rw [hs] at h; exact nomatch h
      | true =>
        cases e : bef R a d with
        | false => rfl
        | true =>
          have := (bef_mem R a d e).2
          rw [single_true hs] at this
          exact absurd ((ordSel_true_iff R c).mp this) hR.1
    rw [ind_addSel hR.1, ind_addSel hR.1, step_aux, ind_or_disj hd1, ind_or_disj hd2, ind_and, ind_and,
      mul_comm (ind (ordSel R a)) (ind (single c d)), sub_add_sub_comm]

/-! ## Injectivity of `Σ_C` on a common endpoint -/

theorem one_ne_negOne : (𝟙 : QStar) ≠ -𝟙 := fun e =>
  two_ne_zero' (K := QStar) ((congrArg (fun x => x + 𝟙) e).trans (neg_add_cancel 𝟙))

theorem zero_ne_negOne : (𝟘 : QStar) ≠ -𝟙 := fun e => one_ne_zero' (neg_eq_zero' e.symm)

theorem tri_inj : ∀ p q p' q' : Bool, ¬ (p = true ∧ q = true) → ¬ (p' = true ∧ q' = true) →
    ind (K := QStar) p + -ind q = ind p' + -ind q' → p = p' := by
  have n10 : ind (K := QStar) true + -ind false = 𝟙 := sub_zero' 𝟙
  have n00 : ind (K := QStar) false + -ind false = 𝟘 := add_neg_cancel _
  have n01 : ind (K := QStar) false + -ind true = -𝟙 := zero_add _
  intro p q p' q' h1 h2 e
  cases p <;> cases q <;> cases p' <;> cases q' <;>
    (try rw [n10] at e) <;> (try rw [n00] at e) <;> (try rw [n01] at e) <;>
    first
    | rfl
    | exact absurd ⟨rfl, rfl⟩ h1
    | exact absurd ⟨rfl, rfl⟩ h2
    | exact absurd e one_ne_zero'
    | exact absurd e.symm one_ne_zero'
    | exact absurd e one_ne_negOne
    | exact absurd e.symm one_ne_negOne
    | exact absurd e zero_ne_negOne
    | exact absurd e.symm zero_ne_negOne

/-- Equal `Σ_C` forces equal order relations. -/
theorem ordSigma_bef {R₁ R₂ : List (Child b)} (h₁ : NodupL R₁) (h₂ : NodupL R₂)
    (hS : ∀ u w, sigmaC respR (ordSel R₁) (ordStages R₁) u w = sigmaC respR (ordSel R₂) (ordStages R₂) u w)
    (x y : Child b) : bef R₁ x y = bef R₂ x y := by
  have e := hS (LV.leaf y) (LV.leaf x)
  rw [ordSigma_leaf R₁ h₁, ordSigma_leaf R₂ h₂] at e
  refine tri_inj _ _ _ _ ?_ ?_ e
  · intro ⟨ha, hb⟩
    rw [bef_antisymm R₁ h₁ x y ha] at hb
    exact nomatch hb
  · intro ⟨ha, hb⟩
    rw [bef_antisymm R₂ h₂ x y ha] at hb
    exact nomatch hb

theorem bef_not_mem_left {R : List (Child b)} {x : Child b} (hx : ordSel R x = false) (y : Child b) :
    bef R x y = false := by
  cases e : bef R x y with
  | false => rfl
  | true => rw [(bef_mem R x y e).1] at hx; exact nomatch hx

theorem bef_not_mem_right {R : List (Child b)} {y : Child b} (hy : ordSel R y = false) (x : Child b) :
    bef R x y = false := by
  cases e : bef R x y with
  | false => rfl
  | true => rw [(bef_mem R x y e).2] at hy; exact nomatch hy

/-- **Reconstruction**: a duplicate-free order is determined by its underlying selection and its
order relation. -/
theorem ord_eq_of_bef : (R₁ R₂ : List (Child b)) → NodupL R₁ → NodupL R₂ →
    (∀ l, ordSel R₁ l = ordSel R₂ l) → (∀ x y, bef R₁ x y = bef R₂ x y) → R₁ = R₂
  | [], [], _, _, _, _ => rfl
  | [], d :: R₂, _, _, hs, _ => by
    have h := (hs d).trans ((ordSel_true_iff (d :: R₂) d).mpr (Or.inl rfl))
    exact nomatch (show false = true from h)
  | c :: R₁, [], _, _, hs, _ => by
    have h := ((ordSel_true_iff (c :: R₁) c).mpr (Or.inl rfl)).symm.trans (hs c)
    exact nomatch (show true = false from h)
  | c :: R₁, d :: R₂, h₁, h₂, hs, hb => by
    have hcd : c = d := by
      cases Child.decEq c d with
      | isTrue e => exact e
      | isFalse n =>
        have hd1 : InL d (c :: R₁) :=
          (ordSel_true_iff _ d).mp ((hs d).trans ((ordSel_true_iff (d :: R₂) d).mpr (Or.inl rfl)))
        have hdR₁ : InL d R₁ := hd1.resolve_left (fun e => n e.symm)
        have hb1 : bef (c :: R₁) d c = true := by
          show ((single c c && ordSel R₁ d) || bef R₁ d c) = true
          rw [single_self, (ordSel_true_iff R₁ d).mpr hdR₁]
          rfl
        have hR₂d : ordSel R₂ d = false := ordSel_false_of_not h₂.1
        have hb2 : bef (d :: R₂) d c = false := by
          show ((single d c && ordSel R₂ d) || bef R₂ d c) = false
          rw [hR₂d, bef_not_mem_left hR₂d c]
          cases single d c <;> rfl
        rw [hb d c, hb2] at hb1
        exact nomatch hb1
    subst hcd
    have hR₁c : ordSel R₁ c = false := ordSel_false_of_not h₁.1
    have hR₂c : ordSel R₂ c = false := ordSel_false_of_not h₂.1
    have hs' : ∀ l, ordSel R₁ l = ordSel R₂ l := fun l => by
      cases Child.decEq l c with
      | isTrue e => rw [e, hR₁c, hR₂c]
      | isFalse n =>
        have e := hs l
        change (ordSel R₁ l || single c l) = (ordSel R₂ l || single c l) at e
        rw [single_ne n] at e
        cases h1 : ordSel R₁ l <;> cases h2 : ordSel R₂ l <;> rw [h1, h2] at e <;>
          first | rfl | exact nomatch e
    have hb' : ∀ x y, bef R₁ x y = bef R₂ x y := fun x y => by
      cases Child.decEq y c with
      | isTrue e => rw [e, bef_not_mem_right hR₁c x, bef_not_mem_right hR₂c x]
      | isFalse n =>
        have e := hb x y
        change ((single c y && ordSel R₁ x) || bef R₁ x y) = ((single c y && ordSel R₂ x) || bef R₂ x y) at e
        rw [single_ne n] at e
        exact e
    rw [ord_eq_of_bef R₁ R₂ h₁.2 h₂.2 hs' hb']

/-- **`Σ_C` is a complete invariant of single-step histories with a common endpoint** (every
arity): two duplicate-free orders of the same selection have equal `Σ_C` iff they are equal. -/
theorem ordSigma_injective {R₁ R₂ : List (Child b)} (h₁ : NodupL R₁) (h₂ : NodupL R₂)
    (hs : ∀ l, ordSel R₁ l = ordSel R₂ l)
    (hS : ∀ u w, sigmaC respR (ordSel R₁) (ordStages R₁) u w = sigmaC respR (ordSel R₂) (ordStages R₂) u w) :
    R₁ = R₂ :=
  ord_eq_of_bef R₁ R₂ h₁ h₂ hs (ordSigma_bef h₁ h₂ hS)

/-- **The map `H ↦ (K_final(H), Σ_C(H))` is injective** on single-step histories from `∅`. -/
theorem ord_final_sigma_injective (v : Word (Child b)) {R₁ R₂ : List (Child b)} (h₁ : NodupL R₁)
    (h₂ : NodupL R₂) (hK : ∀ u w, (ordHist v R₁).finalResp u w = (ordHist v R₂).finalResp u w)
    (hS : ∀ u w, (ordHist v R₁).sigma u w = (ordHist v R₂).sigma u w) : R₁ = R₂ :=
  ordSigma_injective h₁ h₂ (fun l => congrFun (respR_determines hK) l) hS

/-- Equal orders give identical histories (and conversely, by the previous theorem). -/
theorem ordHist_injective (v : Word (Child b)) {R₁ R₂ : List (Child b)} (h₁ : NodupL R₁)
    (h₂ : NodupL R₂) (h : ordHist v R₁ = ordHist v R₂) : R₁ = R₂ :=
  ord_final_sigma_injective v h₁ h₂ (fun u w => by rw [h]) (fun u w => by rw [h])

/-! ## Single-step histories are exactly the orders -/

/-- Strict single-step histories starting from `∅`. -/
def SingleSteps : Sel b → List (Sel b) → Prop
  | x, [] => ∀ i, x i = false
  | x, y :: l => (∃ c, y c = false ∧ x = addSel y c) ∧ SingleSteps y l

theorem singleSteps_ord : (x : Sel b) → (l : List (Sel b)) → SingleSteps x l →
    ∃ R : List (Child b), NodupL R ∧ x = ordSel R ∧ l = ordStages R
  | x, [], h => ⟨[], trivial, funext fun i => h i, rfl⟩
  | x, y :: l, ⟨⟨c, hc, hx⟩, h⟩ => by
    obtain ⟨R, hR, hy, hl⟩ := singleSteps_ord y l h
    refine ⟨c :: R, ⟨fun hm => ?_, hR⟩, ?_, ?_⟩
    · rw [hy, (ordSel_true_iff R c).mpr hm] at hc
      exact nomatch hc
    · rw [hx, hy]
      rfl
    · rw [hl, hy]
      rfl

theorem ord_singleSteps : (R : List (Child b)) → NodupL R → SingleSteps (ordSel R) (ordStages R)
  | [], _ => fun _ => rfl
  | c :: R, hR => ⟨⟨c, ordSel_false_of_not hR.1, rfl⟩, ord_singleSteps R hR.2⟩

/-- **Characterization**: the strict single-step histories from `∅` are exactly the histories of
duplicate-free selection orders. -/
theorem singleSteps_iff_ord (x : Sel b) (l : List (Sel b)) :
    SingleSteps x l ↔ ∃ R : List (Child b), NodupL R ∧ x = ordSel R ∧ l = ordStages R :=
  ⟨singleSteps_ord x l, fun ⟨R, hR, hx, hl⟩ => by rw [hx, hl]; exact ord_singleSteps R hR⟩

/-! ## The last commutator sees only the last child -/

theorem bool_diff1 : ∀ s t : Bool, (s = true → t = false) → ((s || t) && !s) = t := by decide
theorem bool_diff2 : ∀ s t : Bool, (s = true → t = false) → ((s || t) && !t) = s := by decide

theorem ordLast_wedge {c : Child b} {R : List (Child b)} (hc : ¬ InL c R) (u w : LV b) :
    comm (respR (ordSel (c :: R))) (respR (ordSel R)) u w =
      wedge (sigR (single c)) (sigR (ordSel (c :: R))) u w := by
  have hsub : ∀ l, ordSel R l = true → ordSel (c :: R) l = true := ordSel_mono c R
  rw [comm_respR_wedge_nested hsub]
  have d1 : (fun l => ordSel (c :: R) l && !ordSel R l) = single c :=
    funext fun l => bool_diff1 _ _ (single_false_of_mem hc)
  have hsc : ∀ l, single c l = true → ordSel (c :: R) l = true := fun l h => by
    show (ordSel R l || single c l) = true
    rw [h]
    cases ordSel R l <;> rfl
  have d2 : diffSel (ordSel (c :: R)) (single c) = ordSel R :=
    funext fun l => bool_diff2 _ _ (single_false_of_mem hc)
  have split : ∀ z, sigR (ordSel (c :: R)) z = sigR (ordSel R) z + sigR (single c) z := fun z => by
    rw [sigR_split hsc z]
    show sigR (diffSel (ordSel (c :: R)) (single c)) z + _ = _
    rw [d2]
  have hf : sigR (ordSel (c :: R)) = fun z => sigR (ordSel R) z + sigR (single c) z := funext split
  rw [d1, hf, wedge_swap (fun z => sigR (ordSel R) z + sigR (single c) z) (sigR (single c)) u w,
    wedge_add_self, wedge_swap (sigR (ordSel R)) (sigR (single c)) u w]

/-- Same last child and same final selection ⟹ same last commutator. -/
theorem ordLast_eq {c : Child b} {R₁ R₂ : List (Child b)} (h₁ : ¬ InL c R₁) (h₂ : ¬ InL c R₂)
    (hs : ordSel (c :: R₁) = ordSel (c :: R₂)) (u w : LV b) :
    comm (respR (ordSel (c :: R₁))) (respR (ordSel R₁)) u w =
      comm (respR (ordSel (c :: R₂))) (respR (ordSel R₂)) u w := by
  rw [ordLast_wedge h₁, ordLast_wedge h₂, hs]

/-- Different last children ⟹ different last commutators (entry `(e_c, e_d)` is `1` versus
`−1`). -/
theorem ordLast_ne {c d : Child b} {R₁ R₂ : List (Child b)} (h₁ : ¬ InL c R₁) (h₂ : ¬ InL d R₂)
    (hs : ordSel (c :: R₁) = ordSel (d :: R₂)) (hcd : c ≠ d) :
    comm (respR (ordSel (c :: R₁))) (respR (ordSel R₁)) (LV.leaf c) (LV.leaf d) ≠
      comm (respR (ordSel (d :: R₂))) (respR (ordSel R₂)) (LV.leaf c) (LV.leaf d) := by
  rw [ordLast_wedge h₁, ordLast_wedge h₂, ← hs]
  have hc : ordSel (c :: R₁) c = true := (ordSel_true_iff _ c).mpr (Or.inl rfl)
  have hd : ordSel (c :: R₁) d = true := by
    rw [hs]
    exact (ordSel_true_iff _ d).mpr (Or.inl rfl)
  show ind (single c c) * ind (ordSel (c :: R₁) d) + -(ind (ordSel (c :: R₁) c) * ind (single c d)) ≠
    ind (single d c) * ind (ordSel (c :: R₁) d) + -(ind (ordSel (c :: R₁) c) * ind (single d d))
  rw [single_self, single_self, hc, hd, single_ne (fun e => hcd e.symm), single_ne hcd]
  show (𝟙 : QStar) * 𝟙 + -(𝟙 * 𝟘) ≠ 𝟘 * 𝟙 + -(𝟙 * 𝟙)
  rw [mul_one, mul_zero, sub_zero', zero_mul, zero_add]
  exact one_ne_negOne

/-! ## Relabelling of orders -/

theorem single_fwd (σ : CPerm b) (c l : Child b) : single (σ.fwd c) l = single c (σ.bwd l) := by
  cases Child.decEq l (σ.fwd c) with
  | isTrue e => rw [e, σ.bf, single_self, single_self]
  | isFalse n =>
    rw [single_ne n, single_ne (fun e => n (by rw [← e, σ.fb]))]

theorem ordSel_map (σ : CPerm b) : (R : List (Child b)) → ordSel (mapL σ.fwd R) = relabelSel σ (ordSel R)
  | [] => rfl
  | c :: R => funext fun l => by
    show (ordSel (mapL σ.fwd R) l || single (σ.fwd c) l) = (ordSel R (σ.bwd l) || single c (σ.bwd l))
    rw [ordSel_map σ R, single_fwd]
    rfl

theorem ordStages_map (σ : CPerm b) : (R : List (Child b)) →
    ordStages (mapL σ.fwd R) = mapL (relabelSel σ) (ordStages R)
  | [] => rfl
  | c :: R => by
    show ordSel (mapL σ.fwd R) :: ordStages (mapL σ.fwd R) = relabelSel σ (ordSel R) :: _
    rw [ordSel_map, ordStages_map σ R]

/-- An elementwise relabelling of orders is a permutation equivalence of their histories. -/
theorem ord_permEq (v : Word (Child b)) (σ : CPerm b) {R₁ R₂ : List (Child b)}
    (h : mapL σ.fwd R₁ = R₂) : PermEq (ordHist v R₁) (ordHist v R₂) := by
  refine ⟨rfl, σ, ?_, ?_⟩
  · show ordSel R₂ = relabelSel σ (ordSel R₁)
    rw [← h, ordSel_map]
  · show ordStages R₂ = mapL (relabelSel σ) (ordStages R₁)
    rw [← h, ordStages_map]

/-! ## `b = 4`: the 24 complete orders -/

/-- Insert `x` at every position. -/
def insertAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: mapL (List.cons y) (insertAll x l)

/-- All orderings of a list. -/
def permsL {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: l => bindL (insertAll x) (permsL l)

/-- The complete selection orders at `b = 4`. -/
def orders4 : List (List (Child four)) := permsL (Child.enum four)

def n24 : TreeN := TreeN.two * ten + four

/-- **Count**: `4! = 24`. -/
theorem orders4_count : countL orders4 = n24 := by decide +kernel

/-- Boolean duplicate-freeness and completeness. -/
def nodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: l => !memB x l && nodupB l

def completeB (R : List (Child four)) : Bool := allL (fun c => memB c R) (Child.enum four)

def validB (R : List (Child four)) : Bool := nodupB R && completeB R

theorem nodupB_iff {α : Type} [DecidableEq α] : (l : List α) → (nodupB l = true ↔ NodupL l)
  | [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | x :: l => by
    show (!memB x l && nodupB l) = true ↔ (¬ InL x l ∧ NodupL l)
    constructor
    · intro h
      cases hm : memB x l with
      | true => rw [hm] at h; exact nomatch h
      | false =>
        rw [hm] at h
        exact ⟨(memB_false_iff x l).mp hm, (nodupB_iff l).mp h⟩
    · intro ⟨h1, h2⟩
      rw [memB_false h1, (nodupB_iff l).mpr h2]
      rfl

theorem allL_of {α : Type} (p : α → Bool) : (l : List α) → (∀ x, InL x l → p x = true) → allL p l = true
  | [], _ => rfl
  | y :: l, h => by
    show (p y && allL p l) = true
    rw [h y (Or.inl rfl), allL_of p l (fun x hx => h x (Or.inr hx))]
    rfl

theorem completeB_iff (R : List (Child four)) : completeB R = true ↔ ∀ c, InL c R :=
  ⟨fun h c => (memB_iff c R).mp (allL_spec _ _ h c (Child.mem_enum four c)),
    fun h => allL_of _ _ (fun c _ => memB_true (h c))⟩

theorem orders4_valid_check : allL validB orders4 = true := by decide +kernel

theorem orders4_distinct_check : pairwiseB (fun R R' => !decide (R = R')) orders4 = true := by
  decide +kernel

/-- Every listed order is a duplicate-free complete order. -/
theorem orders4_valid (R : List (Child four)) (h : InL R orders4) : NodupL R ∧ ∀ c, InL c R := by
  have hv := allL_spec validB orders4 orders4_valid_check R h
  have h1 : nodupB R = true := by
    cases e : nodupB R with
    | true => rfl
    | false => rw [show validB R = (nodupB R && completeB R) from rfl, e] at hv; exact nomatch hv
  have h2 : completeB R = true := by
    cases e : completeB R with
    | true => rfl
    | false =>
      rw [show validB R = (nodupB R && completeB R) from rfl, e, Bool.and_false] at hv
      exact nomatch hv
  exact ⟨(nodupB_iff R).mp h1, (completeB_iff R).mp h2⟩

/-- The 24 listed orders are pairwise distinct. -/
theorem orders4_distinct : PairwiseL (fun R R' => R ≠ R') orders4 := by
  have h := pairwiseB_spec _ orders4 orders4_distinct_check
  exact pairwiseL_mono (fun R R' (e : (!decide (R = R')) = true) hRR' => by
    rw [hRR', decide_eq_true rfl] at e
    exact nomatch e) h

theorem cov1 : allL (fun a => !completeB [a]) (Child.enum four) = true := by decide +kernel
theorem cov2 : allL (fun a => allL (fun c => !completeB [a, c]) (Child.enum four)) (Child.enum four) = true := by
  decide +kernel
theorem cov3 : allL (fun a => allL (fun c => allL (fun d => !completeB [a, c, d]) (Child.enum four))
    (Child.enum four)) (Child.enum four) = true := by decide +kernel
theorem cov4 : allL (fun a => allL (fun c => allL (fun d => allL (fun e =>
    !validB [a, c, d, e] || memB [a, c, d, e] orders4) (Child.enum four)) (Child.enum four))
    (Child.enum four)) (Child.enum four) = true := by decide +kernel
theorem cov5 : allL (fun a => allL (fun c => allL (fun d => allL (fun e => allL (fun f =>
    !nodupB [a, c, d, e, f]) (Child.enum four)) (Child.enum four)) (Child.enum four))
    (Child.enum four)) (Child.enum four) = true := by decide +kernel

theorem allC4 {p : Child four → Bool} (h : allL p (Child.enum four) = true) (x : Child four) : p x = true :=
  allL_spec p _ h x (Child.mem_enum four x)

theorem not_true_eq {x : Bool} (h : (!x) = true) : x = false := by
  cases x
  · rfl
  · exact nomatch h

def some_child4 : Child four := Child.first (TreeN.zero_lt_succ three)

/-- **Exhaustiveness**: every duplicate-free complete order at `b = 4` is listed. -/
theorem orders4_complete (R : List (Child four)) (hR : NodupL R) (hc : ∀ c, InL c R) :
    InL R orders4 := by
  have hcB := (completeB_iff R).mpr hc
  match R, hR, hc, hcB with
  | [], _, hc, _ => exact (hc some_child4).elim
  | [a], _, _, hcB =>
    rw [not_true_eq (allC4 cov1 a)] at hcB
    exact nomatch hcB
  | [a, c], _, _, hcB =>
    rw [not_true_eq (allC4 (allC4 cov2 a) c)] at hcB
    exact nomatch hcB
  | [a, c, d], _, _, hcB =>
    rw [not_true_eq (allC4 (allC4 (allC4 cov3 a) c) d)] at hcB
    exact nomatch hcB
  | [a, c, d, e], hR, _, hcB =>
    have h := allC4 (allC4 (allC4 (allC4 cov4 a) c) d) e
    have hv : validB [a, c, d, e] = true := by
      show (nodupB [a, c, d, e] && completeB [a, c, d, e]) = true
      rw [(nodupB_iff _).mpr hR, hcB]
      rfl
    rw [hv] at h
    exact (memB_iff _ _).mp h
  | a :: c :: d :: e :: f :: rest, hR, _, _ =>
    have hp : NodupL [a, c, d, e, f] :=
      (FTree.nodup_appL_parts [a, c, d, e, f] rest (show NodupL (appL [a, c, d, e, f] rest) from hR)).1
    have h := not_true_eq (allC4 (allC4 (allC4 (allC4 (allC4 cov5 a) c) d) e) f)
    rw [(nodupB_iff _).mpr hp] at h
    exact nomatch h

/-- Every complete order has the full selection as endpoint. -/
theorem ordSel_complete {R : List (Child b)} (hc : ∀ c, InL c R) : ordSel R = fun _ => true :=
  funext fun l => (ordSel_true_iff R l).mpr (hc l)

/-- **Final response**: all 24 complete histories have the same endpoint and final response
`R_{all}`. -/
theorem orders4_final (v : Word (Child four)) {R₁ R₂ : List (Child four)} (h₁ : InL R₁ orders4)
    (h₂ : InL R₂ orders4) : EndpointEq (ordHist v R₁) (ordHist v R₂) :=
  ⟨rfl, by
    show ordSel R₁ = ordSel R₂
    rw [ordSel_complete (orders4_valid R₁ h₁).2, ordSel_complete (orders4_valid R₂ h₂).2]⟩

/-- **`Σ_C` classification**: on the 24 complete orders, `Σ_C` separates every pair (24 classes). -/
theorem orders4_sigma_iff (v : Word (Child four)) {R₁ R₂ : List (Child four)} (h₁ : InL R₁ orders4)
    (h₂ : InL R₂ orders4) :
    (∀ u w, (ordHist v R₁).sigma u w = (ordHist v R₂).sigma u w) ↔ R₁ = R₂ :=
  ⟨fun hS => ordSigma_injective (orders4_valid R₁ h₁).1 (orders4_valid R₂ h₂).1
      (fun l => congrFun ((orders4_final v h₁ h₂).2) l) hS,
    fun e => fun u w => by rw [e]⟩

/-- **Ordered commutator data classification**: transition equivalence also separates all 24. -/
theorem orders4_trans_iff (v : Word (Child four)) {R₁ R₂ : List (Child four)} (h₁ : InL R₁ orders4)
    (h₂ : InL R₂ orders4) : TransEq (ordHist v R₁) (ordHist v R₂) ↔ R₁ = R₂ := by
  constructor
  · intro h
    refine (orders4_sigma_iff v h₁ h₂).mp ?_
    exact sigma_of_trans h
  · intro e
    rw [e]
    exact exactEq_trans rfl
where
  sigma_of_trans {H₁ H₂ : LocalHistory four} (h : TransEq H₁ H₂) : ∀ u w, H₁.sigma u w = H₂.sigma u w := by
    show ∀ u w, sigmaC respR H₁.final H₁.earlier u w = sigmaC respR H₂.final H₂.earlier u w
    have key : ∀ (x y : Sel four) (l m : List (Sel four)),
        OpListEq (cseq respR x l) (cseq respR y m) → ∀ u w, sigmaC respR x l u w = sigmaC respR y m u w := by
      intro x y l
      induction l generalizing x y with
      | nil =>
        intro m hm u w
        cases m with
        | nil => rfl
        | cons _ _ => exact hm.elim
      | cons z l ih =>
        intro m hm u w
        cases m with
        | nil => exact hm.elim
        | cons z' m =>
          show comm _ _ u w + sigmaC respR z l u w = comm _ _ u w + sigmaC respR z' m u w
          rw [hm.1 u w, ih z z' m hm.2 u w]
    exact key _ _ _ _ h

/-- Lookup permutation between two orders. -/
def lk : List (Child b) → List (Child b) → Child b → Child b
  | [], _, x => x
  | _ :: _, [], x => x
  | a :: R, c :: R', x =>
    match Child.decEq x a with
    | isTrue _ => c
    | isFalse _ => lk R R' x

theorem orders4_perm_check : allL (fun R₁ => allL (fun R₂ =>
    allL (fun x => decide (lk R₂ R₁ (lk R₁ R₂ x) = x)) (Child.enum four) &&
      decide (mapL (lk R₁ R₂) R₁ = R₂)) orders4) orders4 = true := by decide +kernel

theorem perm_check_spec {R₁ R₂ : List (Child four)} (h₁ : InL R₁ orders4) (h₂ : InL R₂ orders4) :
    (∀ x, lk R₂ R₁ (lk R₁ R₂ x) = x) ∧ mapL (lk R₁ R₂) R₁ = R₂ := by
  have h := allL_spec _ _ (allL_spec _ _ orders4_perm_check R₁ h₁) R₂ h₂
  have hA : allL (fun x => decide (lk R₂ R₁ (lk R₁ R₂ x) = x)) (Child.enum four) = true := by
    cases e : allL (fun x => decide (lk R₂ R₁ (lk R₁ R₂ x) = x)) (Child.enum four) with
    | true => rfl
    | false => rw [e] at h; exact nomatch h
  have hB : decide (mapL (lk R₁ R₂) R₁ = R₂) = true := by
    rw [hA] at h
    exact h
  exact ⟨fun x => of_decide_eq_true (allC4 hA x), of_decide_eq_true hB⟩

/-- The permutation carrying one complete order to another. -/
def permOf {R₁ R₂ : List (Child four)} (h₁ : InL R₁ orders4) (h₂ : InL R₂ orders4) : CPerm four :=
  ⟨lk R₁ R₂, lk R₂ R₁, (perm_check_spec h₁ h₂).1, (perm_check_spec h₂ h₁).1⟩

/-- **Permutation classification**: all 24 complete histories are permutation-equivalent (one
class). -/
theorem orders4_perm (v : Word (Child four)) {R₁ R₂ : List (Child four)} (h₁ : InL R₁ orders4)
    (h₂ : InL R₂ orders4) : PermEq (ordHist v R₁) (ordHist v R₂) :=
  ord_permEq v (permOf h₁ h₂) (perm_check_spec h₁ h₂).2

/-- **Last-commutator classification**: two complete orders have the same last commutator iff
they have the same last child. -/
theorem orders4_last_iff (v : Word (Child four)) {c d : Child four} {R₁ R₂ : List (Child four)}
    (h₁ : InL (c :: R₁) orders4) (h₂ : InL (d :: R₂) orders4) :
    (∀ u w, (ordHist v (c :: R₁)).lastComm u w = (ordHist v (d :: R₂)).lastComm u w) ↔ c = d := by
  have hs : ordSel (c :: R₁) = ordSel (d :: R₂) := (orders4_final v h₁ h₂).2
  have n₁ := (orders4_valid _ h₁).1
  have n₂ := (orders4_valid _ h₂).1
  constructor
  · intro h
    cases Child.decEq c d with
    | isTrue e => exact e
    | isFalse n => exact absurd (h (LV.leaf c) (LV.leaf d)) (ordLast_ne n₁.1 n₂.1 hs n)
  · intro e
    subst e
    exact ordLast_eq n₁.1 n₂.1 hs

/-- The first listed element of an order (the last selected child). -/
def headIs (c : Child b) : List (Child b) → Bool
  | [] => false
  | d :: _ => decide (d = c)

def six' : TreeN := six

/-- **Class sizes**: each of the four last-commutator classes contains exactly six orders. -/
theorem orders4_last_class_size : allL (fun c => decide (countP (headIs c) orders4 = six'))
    (Child.enum four) = true := by decide +kernel

end LocalStar
end
