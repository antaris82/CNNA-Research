module

public import LocalStar.ChildPerm
public import LocalStar.Classification
public import LocalStar.HistoryCore
public import LocalStar.LongTrans
public import LocalStar.Transitions

@[expose] public section

/-!
# Task 11 — finite local construction histories

**Carrier.**  A local history at a fixed ambient center `v : Word (Child b)` is a finite sequence
of child selections, stored *latest first*:

`H = ⟨v, A_m, [A_{m-1}, …, A_0]⟩`,  `stages H = A_m :: A_{m-1} :: ⋯ :: A_0`.

Child selections are the existing Boolean selections `Child b → Bool` (`Sel b` is only an
abbreviation); no second subset representation is introduced.  A selection `A` records the
selected primitive star edges `Word.edgeTo v c` (`c ∈ A`); the associated response is the
center-retaining response `R_A` (all selected vertices are terminals).  Terminal *elimination*
(the center-eliminated family `P_A`, or a general labelled configuration `LV b → Bool`) is a
different kind of event and is kept separate: the generic constructions below are parametric in
the response map `resp : α → Op b`.

**Historical observables.**  For a stage list `x :: l` (latest first)
* `cseq resp x l` — the ordered consecutive commutators `[K_{i+1}, K_i]`, latest first;
* `sigmaC resp x l` — their entrywise sum `Σ_C`, all on the one labelled carrier `LV b`.

**Generic results** (any response map): stuttering (repeating a stage) leaves `Σ_C` unchanged
but lengthens `cseq`; `Σ_C` is additive under concatenation; refining a step `x → y` through `m`
changes `Σ_C` by exactly `[x − m, m − y]` (`sigmaC_refine`); exchanging the middle stage of a
two-step path changes `Σ_C` by the difference of two such terms.

**`R`-family results.**  For nested selections the refinement defect is `[R_{x∖m}, R_{m∖y}]`,
nonzero iff both pieces are nonempty; exchanging two disjoint blocks `X, Y` changes `Σ_C` by
exactly `2 [R_Y, R_X]`, independently of the prior selection.  The final response `R_{A_m}`
determines the endpoint selection; `P`-family commutator data of nested histories vanish
identically (history-blind).

**Mandatory two-child control** (`two_child_*`): `H_{ij} : ∅ → {i} → {i,j}` and
`H_{ji} : ∅ → {j} → {i,j}` are endpoint- and response-equivalent, not identical, have last
commutators `C(H_{ij}) = −C(H_{ji}) ≠ 0` (so they are not transition-equivalent and
`Σ_C(H_{ij}) = −Σ_C(H_{ji}) ≠ 0`), and they are permutation-equivalent through the transposition
of `i` and `j`: the distinction is relative to fixed child addresses.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! The generic operator algebra and the generic historical observables (`cseq`, `sigmaC`,
`oldest`, `OpListEq`, refinement / concatenation / exchange identities) live in
`LocalStar.HistoryCore` (Task 13 import repair); this module imports them. -/

/-- The selection abbreviation: the existing Boolean child selections. -/
abbrev Sel (b : TreeN) : Type := Child b → Bool

/-! ## Local histories -/

/-- A finite local construction history at the ambient center `center`: stages
`final :: earlier`, latest first. -/
structure LocalHistory (b : TreeN) where
  center : Word (Child b)
  final : Sel b
  earlier : List (Sel b)

namespace LocalHistory

/-- The stage sequence `A_m, …, A_0` (latest first). -/
def stages (H : LocalHistory b) : List (Sel b) := H.final :: H.earlier

/-- The initial selection `A_0`. -/
def initial (H : LocalHistory b) : Sel b := oldest H.final H.earlier

/-- The response sequence `R_{A_m}, …, R_{A_0}` (center-retaining responses). -/
def responses (H : LocalHistory b) : List (Op b) := mapL respR H.stages

/-- The final response `R_{A_m}`. -/
def finalResp (H : LocalHistory b) : Op b := respR H.final

/-- The ordered commutator sequence `C_{m-1}, …, C_0`, `C_i = [R_{A_{i+1}}, R_{A_i}]`. -/
def comms (H : LocalHistory b) : List (Op b) := cseq respR H.final H.earlier

/-- The aggregate `Σ_C(H)`. -/
def sigma (H : LocalHistory b) : Op b := sigmaC respR H.final H.earlier

/-- The center-eliminated counterparts. -/
def commsP (H : LocalHistory b) : List (Op b) := cseq respP H.final H.earlier
def sigmaP (H : LocalHistory b) : Op b := sigmaC respP H.final H.earlier

end LocalHistory

/-- Nested (admissible) stage lists: every earlier selection is contained in the next one. -/
def Nested : Sel b → List (Sel b) → Prop
  | _, [] => True
  | x, y :: l => (∀ i, y i = true → x i = true) ∧ Nested y l

/-- Strictly nested stage lists. -/
def StrictNested : Sel b → List (Sel b) → Prop
  | _, [] => True
  | x, y :: l => (∀ i, y i = true → x i = true) ∧ y ≠ x ∧ StrictNested y l

theorem StrictNested.nested : {x : Sel b} → {l : List (Sel b)} → StrictNested x l → Nested x l
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨h.1, StrictNested.nested h.2.2⟩

/-- Admissible local selection history (nested selections). -/
def LocalHistory.Admissible (H : LocalHistory b) : Prop := Nested H.final H.earlier

/-! ## Historical relations -/

/-- Exact (labelled) historical equality. -/
def ExactEq (H₁ H₂ : LocalHistory b) : Prop := H₁ = H₂

/-- Endpoint equivalence: same center and same final selection (final subnetwork and terminal
configuration). -/
def EndpointEq (H₁ H₂ : LocalHistory b) : Prop := H₁.center = H₂.center ∧ H₁.final = H₂.final

/-- Response equivalence: equal final center-retaining responses on the common carrier `LV b`. -/
def ResponseEq (H₁ H₂ : LocalHistory b) : Prop := ∀ u w, H₁.finalResp u w = H₂.finalResp u w

/-- Transition equivalence: entrywise equal ordered commutator sequences. -/
def TransEq (H₁ H₂ : LocalHistory b) : Prop := OpListEq H₁.comms H₂.comms

/-- The relabelling of a selection by a center-preserving child permutation (`A ↦ A ∘ σ⁻¹`). -/
def relabelSel (σ : CPerm b) (A : Sel b) : Sel b := fun l => A (σ.bwd l)

/-- Permutation equivalence: one center-preserving child permutation relabels the **entire**
history. -/
def PermEq (H₁ H₂ : LocalHistory b) : Prop :=
  H₁.center = H₂.center ∧ ∃ σ : CPerm b,
    H₂.final = relabelSel σ H₁.final ∧ H₂.earlier = mapL (relabelSel σ) H₁.earlier

theorem exactEq_endpoint {H₁ H₂ : LocalHistory b} (h : ExactEq H₁ H₂) : EndpointEq H₁ H₂ := by
  rw [h]
  exact ⟨rfl, rfl⟩

theorem exactEq_trans {H₁ H₂ : LocalHistory b} (h : ExactEq H₁ H₂) : TransEq H₁ H₂ := by
  unfold ExactEq at h
  subst h
  show OpListEq (cseq respR H₁.final H₁.earlier) (cseq respR H₁.final H₁.earlier)
  generalize cseq respR H₁.final H₁.earlier = l
  induction l with
  | nil => trivial
  | cons X l ih => exact ⟨fun _ _ => rfl, ih⟩

theorem endpoint_response {H₁ H₂ : LocalHistory b} (h : EndpointEq H₁ H₂) : ResponseEq H₁ H₂ :=
  fun u w => by show respR H₁.final u w = respR H₂.final u w; rw [h.2]

/-- The center-retaining response determines the selection (leaf diagonal entries). -/
theorem respR_determines {A A' : Sel b} (h : ∀ u w, respR A u w = respR A' u w) : A = A' :=
  funext fun i => by
    have e := h (LV.leaf i) (LV.leaf i)
    show A i = A' i
    have e' : ind (K := QStar) (A i) * delta i 𝟙 i = ind (A' i) * delta i 𝟙 i := e
    rw [delta_self, mul_one, mul_one] at e'
    exact ind_injective e'

/-- **Endpoint versus response equivalence** for center-retaining histories at one center: they
coincide. -/
theorem response_iff_endpoint {H₁ H₂ : LocalHistory b} (hc : H₁.center = H₂.center) :
    ResponseEq H₁ H₂ ↔ EndpointEq H₁ H₂ :=
  ⟨fun h => ⟨hc, respR_determines h⟩, endpoint_response⟩

/-! ## Selection algebra -/

/-- The empty selection. -/
def emptySel : Sel b := fun _ => false

/-- Union and difference of selections. -/
def unionSel (A X : Sel b) : Sel b := fun l => A l || X l
def diffSel (x m : Sel b) : Sel b := fun l => x l && !m l

theorem ind_or_disj {p q : Bool} (h : p = true → q = false) :
    ind (K := QStar) (p || q) = ind p + ind q := by
  cases p with
  | true => rw [h rfl]; exact (add_zero _).symm
  | false => exact (zero_add _).symm

/-- **Additivity of the center-retaining response**: `R_x = R_{x∖m} + R_m` for `m ⊆ x`. -/
theorem respR_split {x m : Sel b} (hmx : ∀ i, m i = true → x i = true) (u w : LV b) :
    respR x u w = respR (diffSel x m) u w + respR m u w := by
  rw [respR_outer, respR_outer, respR_outer, ← sumC_add]
  refine sumC_congr fun i => ?_
  rw [← right_distrib]
  have key : ind (K := QStar) (x i) = ind (diffSel x m i) + ind (m i) := by
    show ind (x i) = ind (x i && !m i) + ind (m i)
    cases hm : m i with
    | true => rw [hmx i hm]; exact (zero_add _).symm
    | false => cases x i <;> exact (add_zero _).symm
  rw [key]

theorem opSub_respR {x m : Sel b} (hmx : ∀ i, m i = true → x i = true) (u w : LV b) :
    opSub (respR x) (respR m) u w = respR (diffSel x m) u w := by
  show respR x u w + -respR m u w = _
  rw [respR_split hmx u w, add_assoc, add_neg_cancel, add_zero]

/-- **Nested refinement formula** (`y ⊆ m ⊆ x`): `Σ_C` changes by `[R_{x∖m}, R_{m∖y}]`. -/
theorem sigmaR_refine {x m y : Sel b} (hmx : ∀ i, m i = true → x i = true)
    (hym : ∀ i, y i = true → m i = true) (l : List (Sel b)) (u w : LV b) :
    sigmaC respR x (m :: y :: l) u w =
      sigmaC respR x (y :: l) u w + comm (respR (diffSel x m)) (respR (diffSel m y)) u w := by
  rw [sigmaC_refine, comm_congr' (opSub_respR hmx) (opSub_respR hym)]

theorem diffSel_disjoint (x m y : Sel b) (i : Child b) (h : diffSel x m i = true) :
    diffSel m y i = false := by
  show (m i && !y i) = false
  have h' : (x i && !m i) = true := h
  cases hm : m i with
  | false => rfl
  | true => rw [hm] at h'; cases hx : x i <;> rw [hx] at h' <;> exact nomatch h'

/-- Disjoint nonempty selections have a nonzero commutator; otherwise it vanishes. -/
theorem commRR_disjoint_nonzero_iff {X Y : Sel b} (hd : ∀ i, X i = true → Y i = false) :
    (∃ u w, comm (respR X) (respR Y) u w ≠ 𝟘) ↔ (∃ i, X i = true) ∧ (∃ i, Y i = true) := by
  constructor
  · intro ⟨u, w, h⟩
    refine ⟨?_, ?_⟩
    · cases hc : anyC b X with
      | true => exact (anyC_true_iff b X).mp hc
      | false => exact absurd (comm_zero_left (respR_empty X ((anyC_false_iff b X).mp hc)) u w) h
    · cases hc : anyC b Y with
      | true => exact (anyC_true_iff b Y).mp hc
      | false => exact absurd (comm_zero_right (respR_empty Y ((anyC_false_iff b Y).mp hc)) u w) h
  · intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hXj : X j = false := by
      cases hx : X j with
      | false => rfl
      | true => rw [hd j hx] at hj; exact nomatch hj
    refine ⟨LV.leaf i, LV.leaf j, ?_⟩
    rw [comm_respR_wedge]
    show ind (X i) * ind (Y j) + -(ind (Y i) * ind (X j)) ≠ 𝟘
    rw [hi, hj, hd i hi, hXj]
    show (𝟙 : QStar) * 𝟙 + -(𝟘 * 𝟘) ≠ 𝟘
    rw [mul_one, zero_mul, sub_zero']
    exact one_ne_zero'

/-! ## Exchange of two disjoint selection blocks -/

theorem bool_dz1 : ∀ a x y : Bool, (a = true → x = false) → (a = true → y = false) →
    (x = true → y = false) → (((a || x) || y) && !(a || x)) = y := by decide

theorem bool_dz2 : ∀ a x : Bool, (a = true → x = false) → ((a || x) && !a) = x := by decide

theorem bool_dz3 : ∀ a x y : Bool, (a = true → x = false) → (a = true → y = false) →
    (x = true → y = false) → (((a || x) || y) && !(a || y)) = x := by decide

theorem bool_sub1 : ∀ a x : Bool, a = true → (a || x) = true := by decide
theorem bool_sub2 : ∀ a x y : Bool, (a || x) = true → ((a || x) || y) = true := by decide
theorem bool_sub3 : ∀ a x y : Bool, (a || y) = true → ((a || x) || y) = true := by decide

/-- **Exchange theorem** (`R`-family, any arity).  Let `A, X, Y` be pairwise disjoint.  The two
histories `A → A ∪ X → A ∪ X ∪ Y` and `A → A ∪ Y → A ∪ X ∪ Y` (followed by the same earlier
history `l`) have the same endpoint and
`Σ_C(first) = Σ_C(second) + 2 [R_Y, R_X]`,
independently of `A` and of `l`. -/
theorem sigmaR_exchange {A X Y : Sel b} (hAX : ∀ i, A i = true → X i = false)
    (hAY : ∀ i, A i = true → Y i = false) (hXY : ∀ i, X i = true → Y i = false)
    (l : List (Sel b)) (u w : LV b) :
    sigmaC respR (unionSel (unionSel A X) Y) (unionSel A X :: A :: l) u w =
      sigmaC respR (unionSel (unionSel A X) Y) (unionSel A Y :: A :: l) u w +
        (comm (respR Y) (respR X) u w + comm (respR Y) (respR X) u w) := by
  have d1 : diffSel (unionSel (unionSel A X) Y) (unionSel A X) = Y :=
    funext fun i => bool_dz1 _ _ _ (hAX i) (hAY i) (hXY i)
  have d2 : diffSel (unionSel A X) A = X := funext fun i => bool_dz2 _ _ (hAX i)
  have d3 : diffSel (unionSel (unionSel A X) Y) (unionSel A Y) = X :=
    funext fun i => bool_dz3 _ _ _ (hAX i) (hAY i) (hXY i)
  have d4 : diffSel (unionSel A Y) A = Y := funext fun i => bool_dz2 _ _ (hAY i)
  rw [sigmaR_refine (x := unionSel (unionSel A X) Y) (m := unionSel A X) (y := A)
      (fun i h => bool_sub2 (A i) (X i) (Y i) h) (fun i h => bool_sub1 _ (X i) h),
    sigmaR_refine (x := unionSel (unionSel A X) Y) (m := unionSel A Y) (y := A)
      (fun i h => bool_sub3 (A i) (X i) (Y i) h) (fun i h => bool_sub1 _ (Y i) h),
    d1, d2, d3, d4, comm_antisymm (respR Y) (respR X) u w, add_assoc,
    ← add_assoc (-comm (respR Y) (respR X) u w), neg_add_cancel, zero_add]

theorem two_mul_ne_zero {c : QStar} (h : c ≠ 𝟘) : c + c ≠ 𝟘 := by
  rw [← two_mul']
  exact mul_ne_zero' two_ne_zero' h

/-- **Exchange criterion**: the exchange changes `Σ_C` (at some entry) iff both exchanged blocks
are nonempty. -/
theorem sigmaR_exchange_ne_iff {A X Y : Sel b} (hAX : ∀ i, A i = true → X i = false)
    (hAY : ∀ i, A i = true → Y i = false) (hXY : ∀ i, X i = true → Y i = false)
    (l : List (Sel b)) :
    (∃ u w, sigmaC respR (unionSel (unionSel A X) Y) (unionSel A X :: A :: l) u w ≠
      sigmaC respR (unionSel (unionSel A X) Y) (unionSel A Y :: A :: l) u w) ↔
      (∃ i, X i = true) ∧ (∃ i, Y i = true) := by
  have hYX : ∀ i, Y i = true → X i = false := fun i hy => by
    cases hx : X i with
    | false => rfl
    | true => rw [hXY i hx] at hy; exact nomatch hy
  rw [← and_comm_iff, ← commRR_disjoint_nonzero_iff hYX]
  constructor
  · intro ⟨u, w, h⟩
    refine ⟨u, w, fun hz => h ?_⟩
    rw [sigmaR_exchange hAX hAY hXY l u w, hz, add_zero, add_zero]
  · intro ⟨u, w, h⟩
    refine ⟨u, w, fun e => two_mul_ne_zero h ?_⟩
    rw [sigmaR_exchange hAX hAY hXY l u w] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
where
  and_comm_iff {p q : Prop} : (q ∧ p) ↔ (p ∧ q) := ⟨fun ⟨a, c⟩ => ⟨c, a⟩, fun ⟨a, c⟩ => ⟨c, a⟩⟩

/-- **Nested refinement criterion**: refining `y → x` through `m` (`y ⊆ m ⊆ x`) changes `Σ_C`
iff both `x ∖ m` and `m ∖ y` are nonempty. -/
theorem sigmaR_refine_ne_iff {x m y : Sel b} (hmx : ∀ i, m i = true → x i = true)
    (hym : ∀ i, y i = true → m i = true) (l : List (Sel b)) :
    (∃ u w, sigmaC respR x (m :: y :: l) u w ≠ sigmaC respR x (y :: l) u w) ↔
      (∃ i, diffSel x m i = true) ∧ (∃ i, diffSel m y i = true) := by
  rw [← commRR_disjoint_nonzero_iff (diffSel_disjoint x m y)]
  constructor
  · intro ⟨u, w, h⟩
    refine ⟨u, w, fun hz => h ?_⟩
    rw [sigmaR_refine hmx hym l u w, hz, add_zero]
  · intro ⟨u, w, h⟩
    refine ⟨u, w, fun e => h ?_⟩
    rw [sigmaR_refine hmx hym l u w] at e
    exact add_left_cancel (e.trans (add_zero _).symm)

/-! ## The center-eliminated family is history-blind on nested histories -/

theorem nested_commP_zero {x y : Sel b} (hyx : ∀ i, y i = true → x i = true) :
    IsZeroOp (comm (respP x) (respP y)) :=
  (isZeroOp_comm_swap _ _).mp (nested_PP_zero hyx)

/-- Every consecutive `P`-commutator of a nested history vanishes. -/
theorem cseqP_zero : {x : Sel b} → {l : List (Sel b)} → Nested x l →
    ∀ X, InL X (cseq respP x l) → IsZeroOp X
  | _, [], _, _, h => h.elim
  | _, _ :: _, hn, X, h => by
    cases h with
    | inl e => rw [e]; exact nested_commP_zero hn.1
    | inr h => exact cseqP_zero hn.2 X h

/-- `Σ_C^P = 0` for every nested history. -/
theorem sigmaP_zero : {x : Sel b} → {l : List (Sel b)} → Nested x l → ∀ u w, sigmaC respP x l u w = 𝟘
  | _, [], _, _, _ => rfl
  | _, _ :: _, hn, u, w => by
    show comm _ _ u w + sigmaC respP _ _ u w = 𝟘
    rw [nested_commP_zero hn.1 u w, sigmaP_zero hn.2 u w, add_zero]

/-! ## Relabelling equivariance -/

theorem relabelSel_fwd (σ : CPerm b) (A : Sel b) (i : Child b) : relabelSel σ A (σ.fwd i) = A i := by
  show A (σ.bwd (σ.fwd i)) = A i
  rw [σ.bf]

/-- Commutators are equivariant under a relabelling of the carrier. -/
theorem comm_relabel (σ : CPerm b) {X Y X' Y' : Op b}
    (hX : ∀ u w, X' (lvMap σ u) (lvMap σ w) = X u w) (hY : ∀ u w, Y' (lvMap σ u) (lvMap σ w) = Y u w)
    (u w : LV b) : comm X' Y' (lvMap σ u) (lvMap σ w) = comm X Y u w := by
  have key : ∀ (P Q P' Q' : Op b), (∀ u w, P' (lvMap σ u) (lvMap σ w) = P u w) →
      (∀ u w, Q' (lvMap σ u) (lvMap σ w) = Q u w) →
      opMul P' Q' (lvMap σ u) (lvMap σ w) = opMul P Q u w := fun P Q P' Q' hP hQ => by
    show sumV b (fun x => P' (lvMap σ u) x * Q' x (lvMap σ w)) = sumV b (fun x => P u x * Q x w)
    rw [← sumV_perm σ (fun x => P' (lvMap σ u) x * Q' x (lvMap σ w))]
    exact sumV_congr fun x => by rw [hP, hQ]
  show opMul X' Y' _ _ + -opMul Y' X' _ _ = opMul X Y u w + -opMul Y X u w
  rw [key X Y X' Y' hX hY, key Y X Y' X' hY hX]

/-- **Equivariance of the historical observable**: relabelling the whole history by a child
permutation conjugates `Σ_C` by the same permutation. -/
theorem sigmaR_relabel (σ : CPerm b) : (x : Sel b) → (l : List (Sel b)) → (u w : LV b) →
    sigmaC respR (relabelSel σ x) (mapL (relabelSel σ) l) (lvMap σ u) (lvMap σ w) =
      sigmaC respR x l u w
  | _, [], _, _ => rfl
  | x, y :: l, u, w => by
    show comm (respR (relabelSel σ x)) (respR (relabelSel σ y)) _ _ +
      sigmaC respR (relabelSel σ y) (mapL (relabelSel σ) l) _ _ = _
    rw [comm_relabel σ (respR_perm σ (relabelSel_fwd σ x)) (respR_perm σ (relabelSel_fwd σ y)),
      sigmaR_relabel σ y l u w]
    rfl

/-- Equivariance of each consecutive commutator. -/
theorem commR_relabel (σ : CPerm b) (x y : Sel b) (u w : LV b) :
    comm (respR (relabelSel σ x)) (respR (relabelSel σ y)) (lvMap σ u) (lvMap σ w) =
      comm (respR x) (respR y) u w :=
  comm_relabel σ (respR_perm σ (relabelSel_fwd σ x)) (respR_perm σ (relabelSel_fwd σ y)) u w

/-! ## Mandatory two-child historical control -/

/-- `H_{ij} : ∅ → {i} → {i, j}` at the center `v`. -/
def twoHist (v : Word (Child b)) (i j : Child b) : LocalHistory b :=
  ⟨v, pairSel i j, [single i, emptySel]⟩

theorem pairSel_comm (i j : Child b) : pairSel i j = pairSel j i :=
  funext fun l => by
    show (single i l || single j l) = (single j l || single i l)
    cases single i l <;> cases single j l <;> rfl

theorem diff_pair_single {i j : Child b} (hij : i ≠ j) : diffSel (pairSel i j) (single i) = single j :=
  funext fun l => by
    show ((single i l || single j l) && !single i l) = single j l
    cases h1 : single i l with
    | false => cases single j l <;> rfl
    | true =>
      have e : l = i := single_true h1
      rw [single_ne (fun e' => hij (e.symm.trans e'))]
      rfl

theorem twoHist_admissible (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    StrictNested (twoHist v i j).final (twoHist v i j).earlier := by
  have h1 : single i ≠ pairSel i j := fun e => by
    have h := congrFun e j
    change single i j = pairSel i j j at h
    have h2 : pairSel i j j = true := by
      show (single i j || single j j) = true
      rw [single_self]
      cases single i j <;> rfl
    rw [single_ne (fun e' => hij e'.symm), h2] at h
    exact nomatch h
  have h3 : (emptySel : Sel b) ≠ single i := fun e => by
    have h := congrFun e i
    change false = single i i at h
    rw [single_self] at h
    exact nomatch h
  have h4 : StrictNested (single i) [emptySel] := by
    show (∀ l, emptySel l = true → single i l = true) ∧ emptySel ≠ single i ∧ True
    exact ⟨(fun _ h => nomatch (show false = true from h)), h3, trivial⟩
  show (∀ l, single i l = true → pairSel i j l = true) ∧ single i ≠ pairSel i j ∧
    StrictNested (single i) [emptySel]
  exact ⟨single_sub_pairSel i j, h1, h4⟩

/-- The last commutator of `H_{ij}` in wedge form: `[R_{i,j}, R_i] = σ_j ∧ σ_i`. -/
theorem twoHist_last_wedge {i j : Child b} (hij : i ≠ j) (u w : LV b) :
    comm (respR (pairSel i j)) (respR (single i)) u w = wedge (sigR (single j)) (sigR (single i)) u w := by
  rw [comm_respR_wedge_nested (single_sub_pairSel i j)]
  show wedge (sigR (diffSel (pairSel i j) (single i))) (sigR (single i)) u w = _
  rw [diff_pair_single hij]

/-- The ordered commutator data of `H_{ij}`. -/
theorem twoHist_comms (v : Word (Child b)) (i j : Child b) :
    (twoHist v i j).comms =
      [comm (respR (pairSel i j)) (respR (single i)), comm (respR (single i)) (respR emptySel)] := rfl

/-- **D2(a) Endpoint equivalence**: `End(H_{ij}) = End(H_{ji})`. -/
theorem two_child_endpoint (v : Word (Child b)) (i j : Child b) :
    EndpointEq (twoHist v i j) (twoHist v j i) := ⟨rfl, pairSel_comm i j⟩

/-- **D2(b) Final response equality**: `R_{i,j} = R_{j,i}`. -/
theorem two_child_response (v : Word (Child b)) (i j : Child b) :
    ResponseEq (twoHist v i j) (twoHist v j i) :=
  endpoint_response (two_child_endpoint v i j)

/-- The last commutator `C_last(H) = [R_{A_m}, R_{A_{m-1}}]` (of a history with at least one
step; `0` otherwise). -/
def LocalHistory.lastComm (H : LocalHistory b) : Op b :=
  match H.earlier with
  | [] => fun _ _ => 𝟘
  | y :: _ => comm (respR H.final) (respR y)

/-- **D2(c) Opposite last commutators**: `C_last(H_{ij}) = −C_last(H_{ji})`. -/
theorem two_child_last_opposite (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) (u w : LV b) :
    (twoHist v i j).lastComm u w = -(twoHist v j i).lastComm u w := by
  show comm (respR (pairSel i j)) (respR (single i)) u w =
    -comm (respR (pairSel j i)) (respR (single j)) u w
  rw [twoHist_last_wedge hij, twoHist_last_wedge (fun e => hij e.symm), wedge_swap]

/-- **D2(d) Nonvanishing**: `C_last(H_{ij}) ≠ 0`. -/
theorem two_child_last_nonzero (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    ∃ u w, (twoHist v i j).lastComm u w ≠ 𝟘 := mandatory_RR_nonzero hij

/-- `Σ_C(H_{ij}) = C_last(H_{ij})` (the first step starts from `R_∅ = 0`). -/
theorem two_child_sigma (v : Word (Child b)) (i j : Child b) (u w : LV b) :
    (twoHist v i j).sigma u w = (twoHist v i j).lastComm u w := by
  show comm (respR (pairSel i j)) (respR (single i)) u w +
    (comm (respR (single i)) (respR emptySel) u w + 𝟘) = _
  rw [comm_zero_right (respR_empty emptySel (fun _ => rfl)) u w, add_zero, add_zero]
  rfl

/-- **D2(e) Refutation of `End(H₁) = End(H₂) ⟹ Σ_C(H₁) = Σ_C(H₂)`**: the two-child histories
have equal endpoints and opposite, nonzero `Σ_C`. -/
theorem two_child_sigma_opposite (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    (∀ u w, (twoHist v i j).sigma u w = -(twoHist v j i).sigma u w) ∧
      ∃ u w, (twoHist v i j).sigma u w ≠ (twoHist v j i).sigma u w := by
  have hopp : ∀ u w, (twoHist v i j).sigma u w = -(twoHist v j i).sigma u w := fun u w => by
    rw [two_child_sigma, two_child_sigma, two_child_last_opposite v hij]
  refine ⟨hopp, ?_⟩
  obtain ⟨u, w, h⟩ := two_child_last_nonzero v hij
  refine ⟨u, w, fun e => h ?_⟩
  rw [← two_child_sigma]
  have e2 := hopp u w
  rw [← e] at e2
  exact eq_zero_of_eq_neg e2

/-- **Refutation in implication form.** -/
theorem endpoint_not_implies_sigma {i j : Child b} (hij : i ≠ j) (v : Word (Child b)) :
    ¬ ∀ H₁ H₂ : LocalHistory b, EndpointEq H₁ H₂ → ∀ u w, H₁.sigma u w = H₂.sigma u w := by
  intro h
  obtain ⟨u, w, hne⟩ := (two_child_sigma_opposite v hij).2
  exact hne (h _ _ (two_child_endpoint v i j) u w)

/-- **D2(f) Not identical as labelled histories.** -/
theorem two_child_not_exact (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    ¬ ExactEq (twoHist v i j) (twoHist v j i) := fun e => by
  have h : [single i, emptySel] = [single j, (emptySel : Sel b)] := congrArg LocalHistory.earlier e
  have h2 : single i = single j := List.head_eq_of_cons_eq h
  have h3 := congrFun h2 i
  rw [single_self, single_ne hij] at h3
  exact nomatch h3

/-- **D2(g) Distinct under fixed-address historical commutator comparison**: not
transition-equivalent. -/
theorem two_child_not_trans (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    ¬ TransEq (twoHist v i j) (twoHist v j i) := fun h => by
  obtain ⟨u, w, hne⟩ := two_child_last_nonzero v hij
  have e : comm (respR (pairSel i j)) (respR (single i)) u w =
      comm (respR (pairSel j i)) (respR (single j)) u w := h.1 u w
  have e2 := two_child_last_opposite v hij u w
  exact hne (eq_zero_of_eq_neg (e2.trans (congrArg Neg.neg e.symm)))

theorem single_swap {i j : Child b} (hij : i ≠ j) (l : Child b) :
    single i (swapC i j l) = single j l := by
  cases Child.decEq l i with
  | isTrue e =>
    rw [swapC_eq_left e, single_ne (fun e' => hij e'.symm), e, single_ne hij]
  | isFalse n =>
    cases Child.decEq l j with
    | isTrue e => rw [swapC_eq_right n e, single_self, e, single_self]
    | isFalse n' => rw [swapC_eq_self n n', single_ne n, single_ne n']

theorem single_swap' {i j : Child b} (hij : i ≠ j) (l : Child b) :
    single j (swapC i j l) = single i l := by
  cases Child.decEq l i with
  | isTrue e => rw [swapC_eq_left e, single_self, e, single_self]
  | isFalse n =>
    cases Child.decEq l j with
    | isTrue e => rw [swapC_eq_right n e, single_ne hij, e, single_ne (fun e' => hij e'.symm)]
    | isFalse n' => rw [swapC_eq_self n n', single_ne n', single_ne n]

/-- **D2(h) Permutation equivalence**: the transposition of `i` and `j` relabels the entire
history `H_{ij}` into `H_{ji}`.  The distinction above is therefore relative to fixed child
addresses. -/
theorem two_child_perm (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    PermEq (twoHist v i j) (twoHist v j i) := by
  refine ⟨rfl, CPerm.swap i j, ?_, ?_⟩
  · funext l
    show (single j l || single i l) = (single i (swapC i j l) || single j (swapC i j l))
    rw [single_swap hij, single_swap' hij]
  · show [single j, emptySel] = [relabelSel (CPerm.swap i j) (single i), relabelSel (CPerm.swap i j) emptySel]
    have e1 : relabelSel (CPerm.swap i j) (single i) = single j := funext fun l => single_swap hij l
    rw [e1]
    rfl

/-- The fixed-address last commutators of `H_{ij}` and `H_{ji}` are conjugate under the
transposition: `C_last(H_{ji})(σu, σw) = C_last(H_{ij})(u, w)`. -/
theorem two_child_last_conj (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) (u w : LV b) :
    (twoHist v j i).lastComm (lvMap (CPerm.swap i j) u) (lvMap (CPerm.swap i j) w) =
      (twoHist v i j).lastComm u w := by
  show comm (respR (pairSel j i)) (respR (single j)) _ _ = comm (respR (pairSel i j)) (respR (single i)) u w
  have e1 : pairSel j i = relabelSel (CPerm.swap i j) (pairSel i j) := by
    funext l
    show (single j l || single i l) = (single i (swapC i j l) || single j (swapC i j l))
    rw [single_swap hij, single_swap' hij]
  have e2 : single j = relabelSel (CPerm.swap i j) (single i) := funext fun l => (single_swap hij l).symm
  rw [e1, e2]
  exact commR_relabel _ _ _ u w

end LocalStar
end
