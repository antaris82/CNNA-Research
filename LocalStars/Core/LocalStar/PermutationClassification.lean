module

public import LocalStar.ChildPerm
public import LocalStar.SpectralClassification

@[expose] public section

/-!
# Part II — permutation-equivalence classification of local terminal configurations

**Action.**  A center-preserving child permutation is a pair of mutually inverse maps of the child
alphabet (`CPerm b`).  It acts on

* child selections: `A' ∘ σ = A` (`A'` is the image of `A`);
* labelled configurations `B : LV b → Bool` through `lvMap σ` (center fixed, `leaf i ↦ leaf (σ i)`);
* potentials: `f ↦ f ∘ lvMap σ⁻¹`;
* response matrices: `X ↦ U_σ X U_σ⁻¹`, with the coordinate permutation operator
  `U_σ = permOp σ` (`U_σ e_w = e_{σ w}`).

**Equivariance** (`dtnMat_perm`, `act_dtnMat_perm`, `permOp_intertwine`):
`Λ_{σB}(σu, σw) = Λ_B(u, w)`, i.e. `U_σ Λ_B = Λ_{σB} U_σ` — stated as an explicitly indexed
matrix identity, with no inverse matrix needed.

**Criterion** (`perm_equiv_iff`): two configurations are related by a center-preserving child
permutation iff they have the same center status and the same number of retained children.  The
hard direction constructs the permutation by induction on the arity (`perm_exists`), extending a
permutation of the first `b` children and composing with one transposition.

**Distinctions kept.**  Labelled equality, response equality (`OpEq`), and permutation equivalence
are different relations: `{r, i}` and `{r, j}` are equivalent but have different responses
(`equiv_not_opEq`), whereas the center-only configuration and a single-leaf configuration have the
same (zero) response but are not equivalent (`opEq_not_equiv`).  Metric isometry is not used.

**`b = 4` census** (`census9_*`): the 31 nonempty configurations fall into exactly nine classes,
five with retained center (`k = 0,…,4`) and four with eliminated center (`k = 1,…,4`): explicit
representatives, all admissible, pairwise inequivalent, exhaustive.  The class sizes are the class
table `1,4,6,4,1 / 4,6,4,1` (`class_table_*`).  In particular the five singleton (zero-response)
configurations form two classes.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-- Extension of a map of `Child b` to `Child (c :: b)` fixing the new last child. -/
def extFwd {c : UnitChild} (g : Child b → Child b) (x : Child (c :: b)) : Child (c :: b) :=
  match Child.decomp c x with
  | .old y _ => Child.incl c (g y)
  | .new _ => Child.last c b

theorem extFwd_incl {c : UnitChild} (g : Child b → Child b) (y : Child b) :
    extFwd (c := c) g (Child.incl c y) = Child.incl c (g y) := by
  unfold extFwd
  cases Child.decomp c (Child.incl c y) with
  | old y' e => exact congrArg (fun z => Child.incl c (g z)) (Child.incl_injective e).symm
  | new e => exact absurd e.symm (Child.last_ne_incl c y)

theorem extFwd_last {c : UnitChild} (g : Child b → Child b) :
    extFwd (c := c) g (Child.last c b) = Child.last c b := by
  unfold extFwd
  cases Child.decomp c (Child.last c b) with
  | old y' e => exact absurd e (Child.last_ne_incl c y')
  | new _ => rfl

theorem child_cons_cases {c : UnitChild} (x : Child (c :: b)) :
    (∃ y, x = Child.incl c y) ∨ x = Child.last c b :=
  match Child.decomp c x with
  | .old y e => Or.inl ⟨y, e⟩
  | .new e => Or.inr e

theorem extFwd_inv {c : UnitChild} {g h : Child b → Child b} (hgh : ∀ i, h (g i) = i)
    (x : Child (c :: b)) : extFwd h (extFwd g x) = x := by
  rcases child_cons_cases x with ⟨y, e⟩ | e
  · rw [e, extFwd_incl, extFwd_incl, hgh]
  · rw [e, extFwd_last, extFwd_last]

def CPerm.ext {c : UnitChild} (σ : CPerm b) : CPerm (c :: b) :=
  ⟨extFwd σ.fwd, extFwd σ.bwd, extFwd_inv σ.bf, extFwd_inv σ.fb⟩

/-! ## Counting under permutations -/

theorem cnt_perm (σ : CPerm b) {A A' : Child b → Bool} (h : ∀ i, A' (σ.fwd i) = A i) :
    cnt b A = cnt b A' :=
  natCast_injective (K := QStar) (card_perm σ h)

theorem card_cons (c : UnitChild) (A : Child (c :: b) → Bool) :
    card (K := QStar) (c :: b) A = card b (fun i => A (Child.incl c i)) + ind (A (Child.last c b)) := by
  rw [card_eq_sum, card_eq_sum, sumC_cons]

theorem card_eq_of_cnt {A A' : Child b → Bool} (h : cnt b A = cnt b A') :
    card (K := QStar) b A = card b A' := by
  unfold card
  rw [h]

theorem cnt_eq_of_card {A A' : Child b → Bool} (h : card (K := QStar) b A = card b A') :
    cnt b A = cnt b A' := natCast_injective (K := QStar) h

/-! ## Existence of a permutation with equal counts -/

theorem removeSel_self (A : Child b → Bool) (j : Child b) : removeSel A j j = false := by
  show (A j && !(single j j)) = false
  rw [single_self]
  cases A j <;> rfl

theorem removeSel_ne (A : Child b → Bool) {j z : Child b} (h : z ≠ j) : removeSel A j z = A z := by
  show (A z && !(single j z)) = A z
  rw [single_ne h]
  cases A z <;> rfl

theorem card_remove (A : Child b → Bool) {j : Child b} (hj : A j = true) :
    card (K := QStar) b (removeSel A j) + 𝟙 = card b A := by
  have e := congrArg (natCast (K := QStar)) (cnt_remove A hj)
  rw [natCast_add, natCast_one] at e
  exact e

/-- The mixed step: last child retained by `A`, not by `A'`. -/
theorem perm_step_mixed {c : UnitChild}
    (ih : ∀ A A' : Child b → Bool, cnt b A = cnt b A' → ∃ σ : CPerm b, ∀ i, A' (σ.fwd i) = A i)
    (A A' : Child (c :: b) → Bool) (ha : A (Child.last c b) = true)
    (ha' : A' (Child.last c b) = false) (h : card (K := QStar) (c :: b) A = card (c :: b) A') :
    ∃ σ : CPerm (c :: b), ∀ i, A' (σ.fwd i) = A i := by
  rw [card_cons, card_cons, ha, ha', ind_true, ind_false, add_zero] at h
  let A0 : Child b → Bool := fun i => A (Child.incl c i)
  let A0' : Child b → Bool := fun i => A' (Child.incl c i)
  have hex : ∃ j, A0' j = true := by
    cases hany : anyC b A0' with
    | true => exact (anyC_true_iff b A0').mp hany
    | false =>
      have hz : card (K := QStar) b A0' = 𝟘 := by
        unfold card
        rw [(cnt_eq_zero_iff b A0').mpr ((anyC_false_iff b A0').mp hany)]
        rfl
      exact absurd (h.trans hz) (card_succ_ne_zero A0)
  obtain ⟨j, hj⟩ := hex
  have hc : cnt b A0 = cnt b (removeSel A0' j) := by
    apply cnt_eq_of_card
    have e := card_remove A0' hj
    rw [← e] at h
    exact add_right_cancel h
  obtain ⟨σz, hσz⟩ := ih A0 (removeSel A0' j) hc
  refine ⟨CPerm.comp (CPerm.swap (Child.last c b) (Child.incl c j)) (CPerm.ext σz), fun x => ?_⟩
  show A' (swapC (Child.last c b) (Child.incl c j) (extFwd σz.fwd x)) = A x
  rcases child_cons_cases x with ⟨y, e⟩ | e
  · rw [e, extFwd_incl]
    have hne : Child.incl c (σz.fwd y) ≠ Child.last c b :=
      fun e' => Child.last_ne_incl c _ e'.symm
    cases Child.decEq (σz.fwd y) j with
    | isTrue ez =>
      rw [swapC_eq_right hne (by rw [ez]), ha']
      have e2 := hσz y
      rw [ez, removeSel_self] at e2
      exact e2
    | isFalse nz =>
      have hne2 : Child.incl c (σz.fwd y) ≠ Child.incl c j := fun e' => nz (Child.incl_injective e')
      rw [swapC_eq_self hne hne2]
      have e2 := hσz y
      rw [removeSel_ne A0' nz] at e2
      exact e2
  · rw [e, extFwd_last, swapC_left, ha]
    exact hj

/-- **Existence**: selections with the same number of children are related by a child
permutation (`A' ∘ σ = A`). -/
theorem perm_exists : (b : TreeN) → (A A' : Child b → Bool) → cnt b A = cnt b A' →
    ∃ σ : CPerm b, ∀ i, A' (σ.fwd i) = A i
  | [], _, _, _ => ⟨CPerm.id [], fun i => (Child.zero_empty i).elim⟩
  | c :: b, A, A', h => by
    have ih := perm_exists b
    have hq := card_eq_of_cnt (b := c :: b) h
    cases ha : A (Child.last c b) with
    | true =>
      cases ha' : A' (Child.last c b) with
      | false => exact perm_step_mixed ih A A' ha ha' hq
      | true =>
        rw [card_cons, card_cons, ha, ha'] at hq
        obtain ⟨σz, hσz⟩ := ih _ _ (cnt_eq_of_card (add_right_cancel hq))
        refine ⟨CPerm.ext σz, fun x => ?_⟩
        show A' (extFwd σz.fwd x) = A x
        rcases child_cons_cases x with ⟨y, e⟩ | e
        · rw [e, extFwd_incl]; exact hσz y
        · rw [e, extFwd_last, ha, ha']
    | false =>
      cases ha' : A' (Child.last c b) with
      | true =>
        obtain ⟨τ, hτ⟩ := perm_step_mixed ih A' A ha' ha hq.symm
        refine ⟨CPerm.inv τ, fun i => ?_⟩
        show A' (τ.bwd i) = A i
        rw [← hτ, τ.fb]
      | false =>
        rw [card_cons, card_cons, ha, ha'] at hq
        obtain ⟨σz, hσz⟩ := ih _ _ (cnt_eq_of_card (add_right_cancel hq))
        refine ⟨CPerm.ext σz, fun x => ?_⟩
        show A' (extFwd σz.fwd x) = A x
        rcases child_cons_cases x with ⟨y, e⟩ | e
        · rw [e, extFwd_incl]; exact hσz y
        · rw [e, extFwd_last, ha, ha']

/-- Selections: related by a permutation iff they have the same number of children. -/
theorem sel_perm_iff (A A' : Child b → Bool) :
    (∃ σ : CPerm b, ∀ i, A' (σ.fwd i) = A i) ↔ cnt b A = cnt b A' :=
  ⟨fun ⟨σ, h⟩ => cnt_perm σ h, perm_exists b A A'⟩

/-! ## Action on the labelled carrier, potentials and responses -/

/-- Configurations related by a center-preserving child permutation. -/
def PermEquiv (B B' : LV b → Bool) : Prop := ∃ σ : CPerm b, ∀ x, B' (lvMap σ x) = B x

/-- **Necessary-and-sufficient criterion**: same center status and same number of retained
children. -/
theorem perm_equiv_iff (B B' : LV b → Bool) :
    PermEquiv B B' ↔ B LV.center = B' LV.center ∧ cnt b (leafSel B) = cnt b (leafSel B') := by
  constructor
  · intro ⟨σ, h⟩
    exact ⟨(h LV.center).symm, cnt_perm σ (fun i => h (LV.leaf i))⟩
  · intro ⟨hc, hk⟩
    obtain ⟨σ, hσ⟩ := perm_exists b _ _ hk
    refine ⟨σ, fun x => ?_⟩
    cases x with
    | center => exact hc.symm
    | leaf i => exact hσ i

theorem permEquiv_refl (B : LV b → Bool) : PermEquiv B B := (perm_equiv_iff B B).mpr ⟨rfl, rfl⟩

theorem permEquiv_symm {B B' : LV b → Bool} (h : PermEquiv B B') : PermEquiv B' B := by
  obtain ⟨hc, hk⟩ := (perm_equiv_iff B B').mp h
  exact (perm_equiv_iff B' B).mpr ⟨hc.symm, hk.symm⟩

theorem permEquiv_trans {B B' B'' : LV b → Bool} (h1 : PermEquiv B B') (h2 : PermEquiv B' B'') :
    PermEquiv B B'' := by
  obtain ⟨hc, hk⟩ := (perm_equiv_iff B B').mp h1
  obtain ⟨hc', hk'⟩ := (perm_equiv_iff B' B'').mp h2
  exact (perm_equiv_iff B B'').mpr ⟨hc.trans hc', hk.trans hk'⟩

theorem respP_perm (σ : CPerm b) {A A' : Child b → Bool} (h : ∀ i, A' (σ.fwd i) = A i)
    (u w : LV b) : respP A' (lvMap σ u) (lvMap σ w) = respP A u w := by
  cases u with
  | center => cases w <;> rfl
  | leaf i =>
    cases w with
    | center => rfl
    | leaf j =>
      show ind (A' (σ.fwd i)) * ind (A' (σ.fwd j)) * (delta (σ.fwd j) 𝟙 (σ.fwd i) + -inv (card b A')) =
        ind (A i) * ind (A j) * (delta j 𝟙 i + -inv (card b A))
      rw [h, h, delta_perm, card_perm σ h]

/-- **Equivariance of the zero-extended DtN response**: `Λ_{σB}(σu, σw) = Λ_B(u, w)`. -/
theorem dtnMat_perm (σ : CPerm b) {B B' : LV b → Bool} (h : ∀ x, B' (lvMap σ x) = B x)
    (u w : LV b) : dtnMat B' (lvMap σ u) (lvMap σ w) = dtnMat B u w := by
  rw [dtnMat_eq_nf, dtnMat_eq_nf]
  have hc : B' LV.center = B LV.center := h LV.center
  have hl : ∀ i, leafSel B' (σ.fwd i) = leafSel B i := fun i => h (LV.leaf i)
  cases hB : B LV.center with
  | true =>
    rw [nf_retained hB, nf_retained (hc.trans hB)]
    exact respR_perm σ hl u w
  | false =>
    rw [nf_eliminated hB, nf_eliminated (hc.trans hB)]
    exact respP_perm σ hl u w

/-- **Equivariance on potentials**: `Λ_{σB}(f ∘ σ⁻¹) = (Λ_B f) ∘ σ⁻¹`, i.e. `U_σ Λ_B U_σ⁻¹ = Λ_{σB}`. -/
theorem act_dtnMat_perm (σ : CPerm b) {B B' : LV b → Bool} (h : ∀ x, B' (lvMap σ x) = B x)
    (f : LV b → QStar) (u : LV b) :
    act (dtnMat B') (fun x => f (lvMap (CPerm.inv σ) x)) (lvMap σ u) = act (dtnMat B) f u := by
  show sumV b (fun w => dtnMat B' (lvMap σ u) w * f (lvMap (CPerm.inv σ) w)) =
    sumV b (fun w => dtnMat B u w * f w)
  rw [← sumV_perm σ]
  exact sumV_congr fun w => by rw [dtnMat_perm σ h, lvMap_inv]

/-- The coordinate permutation operator `U_σ` (`U_σ e_w = e_{σ w}`). -/
def permOp (σ : CPerm b) : Op b := fun u w => dV (lvMap σ w) u

theorem lvMap_eq_iff (σ : CPerm b) (x u : LV b) : lvMap σ x = u ↔ x = lvMap (CPerm.inv σ) u :=
  ⟨fun e => by rw [← e, lvMap_inv], fun e => by rw [e, lvMap_inv']⟩

theorem dV_lvMap (σ : CPerm b) (x u : LV b) : dV (lvMap σ x) u = dV (lvMap (CPerm.inv σ) u) x := by
  cases LV.decEq u (lvMap σ x) with
  | isTrue e => rw [dV_eq e, dV_eq ((lvMap_eq_iff σ x u).mp e.symm)]
  | isFalse n =>
    rw [dV_ne n, dV_ne (fun e => n ((lvMap_eq_iff σ x u).mpr e).symm)]

/-- **Indexed matrix form of equivariance**: `U_σ Λ_B = Λ_{σB} U_σ`. -/
theorem permOp_intertwine (σ : CPerm b) {B B' : LV b → Bool} (h : ∀ x, B' (lvMap σ x) = B x)
    (u w : LV b) : opMul (permOp σ) (dtnMat B) u w = opMul (dtnMat B') (permOp σ) u w := by
  show sumV b (fun x => dV (lvMap σ x) u * dtnMat B x w) =
    sumV b (fun x => dtnMat B' u x * dV (lvMap σ w) x)
  rw [sumV_congr (fun x => by rw [dV_lvMap]), sumV_dV,
    sumV_congr (fun x => by rw [mul_comm]), sumV_dV]
  rw [← dtnMat_perm σ h, lvMap_inv']

/-! ## Distinctions between the relations -/

/-- **Equivalent but different responses** (`i ≠ j`): `{r, i} ~ {r, j}`, yet `Λ ≠ Λ'`. -/
theorem equiv_not_opEq {i j : Child b} (hij : i ≠ j) :
    PermEquiv (cfg true (single i)) (cfg true (single j)) ∧
      ¬ OpEq (cfg true (single i)) (cfg true (single j)) := by
  refine ⟨(perm_equiv_iff _ _).mpr ⟨rfl, ?_⟩, fun h => ?_⟩
  · show cnt b (single i) = cnt b (single j)
    rw [cnt_single, cnt_single]
  · have e := h (LV.leaf i) (LV.leaf i)
    rw [dtnMat_eq_nf, dtnMat_eq_nf, nf_retained rfl, nf_retained rfl] at e
    have e1 : respR (leafSel (cfg true (single i))) (LV.leaf i) (LV.leaf i) = 𝟙 := by
      show ind (single i i) * delta i 𝟙 i = 𝟙
      rw [single_self, delta_self, ind_true, one_mul]
    have e2 : respR (leafSel (cfg true (single j))) (LV.leaf i) (LV.leaf i) = 𝟘 := by
      show ind (single j i) * delta i 𝟙 i = 𝟘
      rw [single_ne hij, ind_false, zero_mul]
    rw [e1, e2] at e
    exact one_ne_zero' e

/-- **Equal (zero) responses but not equivalent**: center only versus one leaf only. -/
theorem opEq_not_equiv (i : Child b) :
    OpEq (cfg true (fun _ => false)) (cfg false (single i)) ∧
      ¬ PermEquiv (cfg true (fun _ => false)) (cfg false (single i)) := by
  refine ⟨?_, fun h => ?_⟩
  · intro u w
    rw [dtnMat_eq_nf, dtnMat_eq_nf, nf_retained rfl, nf_eliminated rfl]
    exact (respR_empty (leafSel (cfg (b := b) true (fun _ => false))) (fun _ => rfl) u w).trans
      (mandatory_P_single_zero i u w).symm
  · have e := ((perm_equiv_iff _ _).mp h).1
    exact nomatch e

/-! ## The `b = 4` census of permutation classes -/

/-- The first `k` children. -/
def firstK (k : TreeN) : Child b → Bool := fun i =>
  match TreeN.decLT i.idx k with
  | isTrue _ => true
  | isFalse _ => false

/-- The class representative with center flag `v` and `k` retained children. -/
def classRep (v : Bool) (k : TreeN) : LV b → Bool := cfg v (firstK k)

/-- The nine representatives at `b = 4`. -/
def reps9 : List (LV four → Bool) :=
  [classRep true TreeN.zero, classRep true TreeN.one, classRep true TreeN.two, classRep true three,
    classRep true four, classRep false TreeN.one, classRep false TreeN.two, classRep false three,
    classRep false four]

/-- Boolean list predicates. -/
def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: l => p x && allL p l

def anyL {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: l => p x || anyL p l

def pairwiseB {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: l => allL (p x) l && pairwiseB p l

theorem allL_spec {α : Type} (p : α → Bool) : (l : List α) → allL p l = true → ∀ x, InL x l → p x = true
  | [], _, _, hx => hx.elim
  | y :: l, h, x, hx => by
    cases hy : p y with
    | false => rw [show allL p (y :: l) = (p y && allL p l) from rfl, hy] at h; exact nomatch h
    | true =>
      have hl : allL p l = true := by
        rw [show allL p (y :: l) = (p y && allL p l) from rfl, hy] at h
        exact h
      cases hx with
      | inl e => rw [e]; exact hy
      | inr hx => exact allL_spec p l hl x hx

theorem anyL_spec {α : Type} (p : α → Bool) : (l : List α) → anyL p l = true → ∃ x, InL x l ∧ p x = true
  | [], h => nomatch h
  | y :: l, h => by
    cases hy : p y with
    | true => exact ⟨y, Or.inl rfl, hy⟩
    | false =>
      rw [show anyL p (y :: l) = (p y || anyL p l) from rfl, hy] at h
      obtain ⟨x, hx, hp⟩ := anyL_spec p l h
      exact ⟨x, Or.inr hx, hp⟩

theorem pairwiseB_spec {α : Type} (p : α → α → Bool) : (l : List α) → pairwiseB p l = true →
    PairwiseL (fun x y => p x y = true) l
  | [], _ => trivial
  | y :: l, h => by
    cases ha : allL (p y) l with
    | false => rw [show pairwiseB p (y :: l) = (allL (p y) l && pairwiseB p l) from rfl, ha] at h; exact nomatch h
    | true =>
      rw [show pairwiseB p (y :: l) = (allL (p y) l && pairwiseB p l) from rfl, ha] at h
      exact ⟨allL_spec (p y) l ha, pairwiseB_spec p l h⟩

/-- Boolean key equality `(center, k)`. -/
def keyEq (B B' : LV b → Bool) : Bool :=
  !(boolNe (B LV.center) (B' LV.center)) && eqN (cnt b (leafSel B)) (cnt b (leafSel B'))

theorem keyEq_iff (B B' : LV b → Bool) :
    keyEq B B' = true ↔ (B LV.center = B' LV.center ∧ cnt b (leafSel B) = cnt b (leafSel B')) := by
  unfold keyEq
  constructor
  · intro h
    cases h1 : boolNe (B LV.center) (B' LV.center) with
    | true => rw [h1] at h; exact nomatch h
    | false =>
      rw [h1] at h
      refine ⟨?_, (eqN_iff _ _).mp h⟩
      cases e : decide (B LV.center = B' LV.center) with
      | true => exact of_decide_eq_true e
      | false =>
        have := (boolNe_true_iff _ _).mpr (of_decide_eq_false e)
        rw [h1] at this
        exact nomatch this
  · intro ⟨hc, hk⟩
    have h1 : boolNe (B LV.center) (B' LV.center) = false := by
      cases e : boolNe (B LV.center) (B' LV.center) with
      | false => rfl
      | true => exact absurd hc ((boolNe_true_iff _ _).mp e)
    rw [h1, (eqN_iff _ _).mpr hk]
    rfl

theorem keyEq_iff_equiv (B B' : LV b → Bool) : keyEq B B' = true ↔ PermEquiv B B' :=
  (keyEq_iff B B').trans (perm_equiv_iff B B').symm

theorem pairwiseL_mono {α : Type} {R S : α → α → Prop} (hRS : ∀ x y, R x y → S x y) :
    {l : List α} → PairwiseL R l → PairwiseL S l
  | [], _ => trivial
  | _ :: _, h => ⟨fun y hy => hRS _ _ (h.1 y hy), pairwiseL_mono hRS h.2⟩

theorem census9_admissible_check : allL nonemptyB reps9 = true := by decide +kernel

/-- **Nine classes**: there are nine representatives. -/
theorem census9_count : countL reps9 = nine := rfl

/-- Every representative is an admissible (nonempty) configuration. -/
theorem census9_admissible (R : LV four → Bool) (h : InL R reps9) : InL R (configs four) :=
  (mem_configs R).mpr ((nonemptyB_iff R).mp (allL_spec nonemptyB reps9 census9_admissible_check R h))

theorem census9_distinct_check : pairwiseB (fun X Y => !(keyEq X Y)) reps9 = true := by decide +kernel

/-- **Distinctness**: the nine representatives are pairwise inequivalent. -/
theorem census9_distinct : PairwiseL (fun X Y => ¬ PermEquiv X Y) reps9 := by
  have h := pairwiseB_spec _ reps9 census9_distinct_check
  refine pairwiseL_mono (fun X Y hXY hE => ?_) h
  rw [← keyEq_iff_equiv] at hE
  rw [hE] at hXY
  exact nomatch hXY

theorem census9_cover_check :
    allL (fun B => anyL (fun R => keyEq B R) reps9) (configs four) = true := by decide +kernel

/-- **Exhaustiveness**: every one of the 31 admissible configurations is equivalent to one of the
nine representatives. -/
theorem census9_cover (B : LV four → Bool) (hB : InL B (configs four)) :
    ∃ R, InL R reps9 ∧ PermEquiv B R := by
  obtain ⟨R, hR, hk⟩ := anyL_spec _ reps9 (allL_spec _ _ census9_cover_check B hB)
  exact ⟨R, hR, (keyEq_iff_equiv B R).mp hk⟩

/-- Split of the nine classes: five with retained center, four with eliminated center. -/
theorem census9_split :
    countP (fun R => R LV.center) reps9 = five ∧ countP (fun R => !(R LV.center)) reps9 = four := by
  decide +kernel

/-- The five singleton configurations (all with zero response) form exactly two classes:
the center-only class `(retained, 0)` and the single-leaf class `(eliminated, 1)`. -/
theorem census9_singletons :
    countP (fun R => singletonB R) reps9 = TreeN.two := by decide +kernel

/-- **Class sizes**: the class of each representative inside the 31 configurations has
`1, 4, 6, 4, 1` (center retained) and `4, 6, 4, 1` (center eliminated) members. -/
theorem census9_sizes :
    mapL (fun R => countP (fun B => keyEq B R) (configs four)) reps9 =
      [TreeN.one, four, six, four, TreeN.one, four, six, four, TreeN.one] := by
  decide +kernel

end LocalStar
end
