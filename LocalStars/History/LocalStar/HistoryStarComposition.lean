module

public import LocalStar.CompositionTransport
public import LocalStar.HistoryComposition
public import LocalStar.HistoryIncrements

@[expose] public section

/-!
# Task 13 — historical observables on the common two-star carrier (Maps B, C, E)

**Common carrier.**  All operators below live on the one explicit union carrier `UV b` of the
outward stars at `v` and `w = c :: v` (`UOp b`, products `umul`, commutators `ucomm`).  It is
fixed throughout.  A local operator `X : Op b` of the first star is represented on it only
through the existing transport `tr X = F X Fᵀ` (`CompositionTransport`).

**Historical observables on `UV b`** (latest first, as in `LocalHistory`/`HistoryIncrements`).
For a stage list `x :: l` of operators on `UV b`:
* `uSigma x l = Σ_i [K_{i+1}, K_i]`;
* `uIncs x l = [D_{m−1}, …, D_0]` with `D_i = K_{i+1} − K_i`;
* `uOmega ds = Σ_{j<i} [D_i, D_j]`.

The oldest stage is the existing generic `oldest`.  These are the `UV b` counterparts of `sigmaC`,
`incs`, `omegaH`.  They are needed because composed-star operators (`K₁`, `K₂`, `L_right`, …) are
not transports of local operators (`C10_not_transport`), so the local observables cannot be used
for them.

**Results.**
* `uSigma_increments`: `Σ_C = [K_m, K_0] + Ω` on `UV b`.
* `uOmega_append`: `Ω(H₁·H₂) = Ω(H₁) + Ω(H₂) + [Δ_{H₂}, Δ_{H₁}]`, where `H₁` is chronologically
  first.  This is the second-order composition law on the common carrier.
* Transport compatibility (PRESERVED): for every response map and every local history,
  `uSigma (tr ∘ resp) = tr (sigmaC resp)` and `uOmega (tr ∘ incs) = tr (omegaH (incs …))`
  (`uSigma_tr`, `uOmega_tr`).  Local historical observables embed exactly.
* **B1. Same final two-star network, different histories** (`starHistL`: `0 → L_left → K₁`,
  `starHistR`: `0 → L_right → K₁`):
  * the final stage is the same network operator `K₁ = L_left + L_right`;
  * `Σ_C = Ω = C₁₀` for the first history and `Σ_C = Ω = −C₁₀` for the second;
  * the two values differ at `(e_{c::c::v}, e_v)`, where they are `1` and `−1`.
* **B2. Cross term** (`starHistL_cross`): splitting the first history into its two one-step
  histories, both local `Ω` vanish and the cross term is `[L_right, L_left] = C₁₀`.  This term is
  NEW: it is not the transport of any first-star operator (`starHistL_cross_new`).  Historical
  observables do not simply add under star composition.
* **Cross-term criteria** (Map C):
  * `ucomm_disjoint_support`: operators supported on disjoint vertex sets commute;
  * `edge_disjoint_not_commuting`: the adjacent stars have disjoint primitive edge sets, but
    `[L_right, L_left] ≠ 0`, because they share the vertex `w`;
  * `cross_same_center_iff`: increments transported from the same center commute iff the local
    ones do, so the local classification `commRR_nonzero_iff` applies verbatim.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! ## Entrywise operations on the union carrier -/

def uZero : UOp b := fun _ _ => 𝟘

def uAdd (X Y : UOp b) : UOp b := fun x y => X x y + Y x y

def uSub (X Y : UOp b) : UOp b := fun x y => X x y + -Y x y

theorem umul_neg_left (X Z : UOp b) (x y : UV b) :
    umul (fun s t => -X s t) Z x y = -umul X Z x y := by
  show sumU b (fun z => -X x z * Z z y) = -sumU b (fun z => X x z * Z z y)
  rw [← sumU_neg]
  exact sumU_congr fun z => neg_mul _ _

theorem umul_neg_right (X Z : UOp b) (x y : UV b) :
    umul Z (fun s t => -X s t) x y = -umul Z X x y := by
  show sumU b (fun z => Z x z * -X z y) = -sumU b (fun z => Z x z * X z y)
  rw [← sumU_neg]
  exact sumU_congr fun z => mul_neg _ _

theorem ucomm_add_right (X Y Z : UOp b) (x y : UV b) :
    ucomm Z (fun s t => X s t + Y s t) x y = ucomm Z X x y + ucomm Z Y x y := by
  rw [ucomm_antisymm, ucomm_add_left, ucomm_antisymm X Z, ucomm_antisymm Y Z, neg_add]

theorem ucomm_neg_left (X Z : UOp b) (x y : UV b) :
    ucomm (fun s t => -X s t) Z x y = -ucomm X Z x y := by
  show umul _ Z x y + -umul Z _ x y = -(umul X Z x y + -umul Z X x y)
  rw [umul_neg_left, umul_neg_right, neg_add]

theorem ucomm_neg_right (X Z : UOp b) (x y : UV b) :
    ucomm Z (fun s t => -X s t) x y = -ucomm Z X x y := by
  rw [ucomm_antisymm, ucomm_neg_left, ucomm_antisymm X Z]

theorem ucomm_sub_left (X Y Z : UOp b) (x y : UV b) :
    ucomm (uSub X Y) Z x y = ucomm X Z x y + -ucomm Y Z x y := by
  show ucomm (fun s t => X s t + -Y s t) Z x y = _
  rw [ucomm_add_left, ucomm_neg_left]

theorem ucomm_sub_right (X Y Z : UOp b) (x y : UV b) :
    ucomm Z (uSub X Y) x y = ucomm Z X x y + -ucomm Z Y x y := by
  show ucomm Z (fun s t => X s t + -Y s t) x y = _
  rw [ucomm_add_right, ucomm_neg_right]

theorem ucomm_zero_left (Z : UOp b) (x y : UV b) : ucomm uZero Z x y = 𝟘 := by
  show sumU b (fun z => 𝟘 * Z z y) + -sumU b (fun z => Z x z * 𝟘) = 𝟘
  rw [sumU_eq_zero (fun z => zero_mul _), sumU_eq_zero (fun z => mul_zero _), neg_zero, add_zero]

theorem ucomm_zero_right (Z : UOp b) (x y : UV b) : ucomm Z uZero x y = 𝟘 := by
  rw [ucomm_antisymm, ucomm_zero_left, neg_zero]

theorem ucomm_congr_right (X : UOp b) {Y Y' : UOp b} (h : ∀ s t, Y s t = Y' s t) (x y : UV b) :
    ucomm X Y x y = ucomm X Y' x y := ucomm_congr (fun _ _ => rfl) h x y

theorem ucomm_congr_left {X X' : UOp b} (Y : UOp b) (h : ∀ s t, X s t = X' s t) (x y : UV b) :
    ucomm X Y x y = ucomm X' Y x y := ucomm_congr h (fun _ _ => rfl) x y

/-- **Triangle identity** on `UV b`: `[z − m, m − y] = [z, m] + [m, y] − [z, y]`. -/
theorem ucomm_triangle (z m y : UOp b) (s t : UV b) :
    ucomm (uSub z m) (uSub m y) s t = ucomm z m s t + ucomm m y s t + -ucomm z y s t := by
  rw [ucomm_sub_left, ucomm_sub_right, ucomm_sub_right, ucomm_self m s t]
  exact tri_aux _ _ _

/-! ## Historical observables on the common carrier -/

/-- Entrywise sum of a finite list of operators on `UV b`. -/
def uSumL : List (UOp b) → UOp b
  | [] => uZero
  | D :: ds => fun x y => D x y + uSumL ds x y

/-- Ordered increments `[D_{m−1}, …, D_0]` of the stage list `x :: l` (latest first). -/
def uIncs : UOp b → List (UOp b) → List (UOp b)
  | _, [] => []
  | x, y :: l => uSub x y :: uIncs y l

/-- The second-order observable `Ω = Σ_{j<i} [D_i, D_j]` on `UV b`. -/
def uOmega : List (UOp b) → UOp b
  | [] => uZero
  | D :: ds => fun x y => ucomm D (uSumL ds) x y + uOmega ds x y

/-- The historical commutator sum `Σ_C = Σ_i [K_{i+1}, K_i]` on `UV b`. -/
def uSigma : UOp b → List (UOp b) → UOp b
  | _, [] => uZero
  | x, y :: l => fun s t => ucomm x y s t + uSigma y l s t

theorem uSumL_appL : (l m : List (UOp b)) → (x y : UV b) →
    uSumL (appL l m) x y = uSumL l x y + uSumL m x y
  | [], m, x, y => (zero_add _).symm
  | D :: l, m, x, y => by
    show D x y + uSumL (appL l m) x y = D x y + uSumL l x y + uSumL m x y
    rw [uSumL_appL l m x y, add_assoc]

/-- **Telescoping**: `Σ_i D_i = K_m − K_0`. -/
theorem uSumL_uIncs : (x : UOp b) → (l : List (UOp b)) → (s t : UV b) →
    uSumL (uIncs x l) s t = x s t + -oldest x l s t
  | x, [], s, t => (add_neg_cancel (x s t)).symm
  | x, y :: l, s, t => by
    show x s t + -y s t + uSumL (uIncs y l) s t = x s t + -oldest y l s t
    rw [uSumL_uIncs y l s t, add_assoc, ← add_assoc (-y s t), neg_add_cancel, zero_add]

/-- **Increment formula on the common carrier**: `Σ_C = [K_m, K_0] + Ω`. -/
theorem uSigma_increments : (x : UOp b) → (l : List (UOp b)) → (s t : UV b) →
    uSigma x l s t = ucomm x (oldest x l) s t + uOmega (uIncs x l) s t
  | x, [], s, t => by
    show (𝟘 : QStar) = ucomm x x s t + 𝟘
    rw [ucomm_self x s t, add_zero]
  | x, y :: l, s, t => by
    show ucomm x y s t + uSigma y l s t =
      ucomm x (oldest y l) s t + (ucomm (uSub x y) (uSumL (uIncs y l)) s t + uOmega (uIncs y l) s t)
    rw [uSigma_increments y l s t,
      ucomm_congr_right (uSub x y) (uSumL_uIncs y l) s t]
    show _ = ucomm x (oldest y l) s t + (ucomm (uSub x y) (uSub y (oldest y l)) s t + _)
    rw [ucomm_triangle]
    exact (central_aux _ _ _ _).symm

/-- `Σ_C = Ω` when the oldest stage is the zero operator. -/
theorem uSigma_zero_initial (x : UOp b) (l : List (UOp b)) (h : ∀ s t, oldest x l s t = 𝟘)
    (s t : UV b) : uSigma x l s t = uOmega (uIncs x l) s t := by
  rw [uSigma_increments, ucomm_congr_right x (Y' := uZero) h, ucomm_zero_right, zero_add]

/-- **Second-order composition law on the common carrier** (`Al` chronologically before `Bl`):
`Ω(appL Bl Al) = Ω(Bl) + Ω(Al) + [Δ_B, Δ_A]`, with `Δ = Σ` of the increments. -/
theorem uOmega_append : (Bl Al : List (UOp b)) → (x y : UV b) →
    uOmega (appL Bl Al) x y = uOmega Bl x y + uOmega Al x y + ucomm (uSumL Bl) (uSumL Al) x y
  | [], Al, x, y => by
    show uOmega Al x y = 𝟘 + uOmega Al x y + ucomm uZero (uSumL Al) x y
    rw [ucomm_zero_left, zero_add, add_zero]
  | D :: Bl, Al, x, y => by
    show ucomm D (uSumL (appL Bl Al)) x y + uOmega (appL Bl Al) x y =
      ucomm D (uSumL Bl) x y + uOmega Bl x y + uOmega Al x y +
        ucomm (fun s t => D s t + uSumL Bl s t) (uSumL Al) x y
    rw [ucomm_congr_right D (uSumL_appL Bl Al) x y, ucomm_add_right, uOmega_append Bl Al x y,
      ucomm_add_left]
    exact concat_aux _ _ _ _ _

theorem uIncs_append : (x : UOp b) → (p q : List (UOp b)) →
    uIncs x (appL p q) = appL (uIncs x p) (uIncs (oldest x p) q)
  | _, [], _ => rfl
  | _, y :: p, q => congrArg (List.cons _) (uIncs_append y p q)

/-- A single increment has vanishing second-order observable. -/
theorem uOmega_single (D : UOp b) (x y : UV b) : uOmega [D] x y = 𝟘 := by
  show ucomm D uZero x y + 𝟘 = 𝟘
  rw [ucomm_zero_right, add_zero]

/-- Skew-symmetry of `Σ_C` for symmetric stages. -/
theorem uSigma_skew : (x : UOp b) → (l : List (UOp b)) → UIsSymm x →
    (∀ y, InL y l → UIsSymm y) → UIsSkew (uSigma x l)
  | _, [], _, _ => fun _ _ => neg_zero.symm
  | x, y :: l, hx, hl => fun s t => by
    show ucomm x y s t + uSigma y l s t = -(ucomm x y t s + uSigma y l t s)
    rw [ucomm_skew hx (hl y (Or.inl rfl)) s t,
      uSigma_skew y l (hl y (Or.inl rfl)) (fun z hz => hl z (Or.inr hz)) s t, neg_add]

/-! ## Transport of local histories (PRESERVED) -/

theorem tr_add (X Y : Op b) (x y : UV b) :
    tr (fun u w => X u w + Y u w) x y = tr X x y + tr Y x y := by
  cases x <;> cases y <;> first | rfl | exact (zero_add _).symm

theorem tr_neg (X : Op b) (x y : UV b) : tr (fun u w => -X u w) x y = -tr X x y := by
  cases x <;> cases y <;> first | rfl | exact neg_zero.symm

theorem tr_sub (X Y : Op b) (x y : UV b) : tr (opSub X Y) x y = uSub (tr X) (tr Y) x y := by
  show tr (fun u w => X u w + -Y u w) x y = tr X x y + -tr Y x y
  rw [tr_add, tr_neg Y x y]

theorem tr_zero (x y : UV b) : tr (opZero : Op b) x y = uZero x y := by
  cases x <;> cases y <;> rfl

theorem uSumL_tr : (ds : List (Op b)) → (x y : UV b) →
    uSumL (mapL tr ds) x y = tr (opSumL ds) x y
  | [], x, y => (tr_zero x y).symm
  | D :: ds, x, y => by
    show tr D x y + uSumL (mapL tr ds) x y = tr (fun u w => D u w + opSumL ds u w) x y
    rw [uSumL_tr ds x y, tr_add]

/-- Pointwise equality of operator lists, entry by entry. -/
def UListEq : List (UOp b) → List (UOp b) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | X :: l, Y :: m => (∀ s t, X s t = Y s t) ∧ UListEq l m

theorem uSumL_congr : {l m : List (UOp b)} → UListEq l m → ∀ s t, uSumL l s t = uSumL m s t
  | [], [], _, _, _ => rfl
  | X :: l, Y :: m, h, s, t => by
    show X s t + uSumL l s t = Y s t + uSumL m s t
    rw [h.1 s t, uSumL_congr h.2 s t]

theorem uOmega_congr : {l m : List (UOp b)} → UListEq l m → ∀ s t, uOmega l s t = uOmega m s t
  | [], [], _, _, _ => rfl
  | X :: l, Y :: m, h, s, t => by
    show ucomm X (uSumL l) s t + uOmega l s t = ucomm Y (uSumL m) s t + uOmega m s t
    rw [ucomm_congr h.1 (uSumL_congr h.2) s t, uOmega_congr h.2 s t]

theorem uIncs_tr {α : Type} (resp : α → Op b) : (x : α) → (l : List α) →
    UListEq (uIncs (tr (resp x)) (mapL (fun a => tr (resp a)) l)) (mapL tr (incs resp x l))
  | _, [] => trivial
  | x, y :: l => ⟨fun s t => (tr_sub (resp x) (resp y) s t).symm, uIncs_tr resp y l⟩

theorem uOmega_tr_list : (ds : List (Op b)) → (x y : UV b) →
    uOmega (mapL tr ds) x y = tr (omegaH ds) x y
  | [], x, y => (tr_zero x y).symm
  | D :: ds, x, y => by
    show ucomm (tr D) (uSumL (mapL tr ds)) x y + uOmega (mapL tr ds) x y =
      tr (fun u w => comm D (opSumL ds) u w + omegaH ds u w) x y
    rw [ucomm_congr_right (tr D) (uSumL_tr ds) x y, tr_comm, uOmega_tr_list ds x y, tr_add]

/-- **Transport of the second-order observable**: for every response map and local history,
`Ω` of the transported history is the transport of the local `Ω` (PRESERVED). -/
theorem uOmega_tr {α : Type} (resp : α → Op b) (x : α) (l : List α) (s t : UV b) :
    uOmega (uIncs (tr (resp x)) (mapL (fun a => tr (resp a)) l)) s t =
      tr (omegaH (incs resp x l)) s t := by
  rw [uOmega_congr (uIncs_tr resp x l) s t, uOmega_tr_list]

/-- **Transport of the historical commutator sum** (PRESERVED). -/
theorem uSigma_tr {α : Type} (resp : α → Op b) : (x : α) → (l : List α) → (s t : UV b) →
    uSigma (tr (resp x)) (mapL (fun a => tr (resp a)) l) s t = tr (sigmaC resp x l) s t
  | _, [], s, t => (tr_zero s t).symm
  | x, y :: l, s, t => by
    show ucomm (tr (resp x)) (tr (resp y)) s t + uSigma (tr (resp y)) (mapL _ l) s t =
      tr (fun u w => comm (resp x) (resp y) u w + sigmaC resp y l u w) s t
    rw [tr_comm, uSigma_tr resp y l s t, tr_add]

/-! ## B1: two histories of the same final two-star network -/

/-- History `0 → L_left → K₁` (left star first), stored latest first. -/
def starHistL (c : Child b) : List (UOp b) := [Lleft c, uZero]

/-- History `0 → L_right → K₁` (right star first), stored latest first. -/
def starHistR (c : Child b) : List (UOp b) := [Lright c, uZero]

/-- `[L_right, L_left] = C₁₀`. -/
theorem ucomm_Lright_Lleft (c : Child b) (x y : UV b) :
    ucomm (Lright c) (Lleft c) x y = C10 c x y := by
  rw [← compose_left_first, compose_left_eq_C10]

/-- Both histories end in the same final network operator `K₁ = L_left + L_right`, and their
intermediate responses differ. -/
theorem starHist_same_final (c : Child b) :
    (∀ x y, K1 c x y = Lleft c x y + Lright c x y) ∧
      Lleft c UV.left UV.left ≠ Lright c UV.left UV.left :=
  ⟨compose_same_final c, compose_intermediate_ne c⟩

theorem starHistL_sigma (c : Child b) (x y : UV b) : uSigma (K1 c) (starHistL c) x y = C10 c x y := by
  show ucomm (K1 c) (Lleft c) x y + (ucomm (Lleft c) uZero x y + 𝟘) = C10 c x y
  rw [ucomm_zero_right, add_zero, add_zero, compose_left_eq_C10]

theorem starHistR_sigma (c : Child b) (x y : UV b) :
    uSigma (K1 c) (starHistR c) x y = -C10 c x y := by
  show ucomm (K1 c) (Lright c) x y + (ucomm (Lright c) uZero x y + 𝟘) = -C10 c x y
  rw [ucomm_zero_right, add_zero, add_zero, compose_opposite, compose_left_eq_C10]

theorem starHistL_omega (c : Child b) (x y : UV b) :
    uOmega (uIncs (K1 c) (starHistL c)) x y = C10 c x y := by
  rw [← uSigma_zero_initial (K1 c) (starHistL c) (fun _ _ => rfl), starHistL_sigma]

theorem starHistR_omega (c : Child b) (x y : UV b) :
    uOmega (uIncs (K1 c) (starHistR c)) x y = -C10 c x y := by
  rw [← uSigma_zero_initial (K1 c) (starHistR c) (fun _ _ => rfl), starHistR_sigma]

theorem one_ne_neg_one : (𝟙 : QStar) ≠ -𝟙 := fun e =>
  one_ne_zero' (eq_zero_of_eq_neg e)

/-- **B1 (static vs historical, two stars).**  The two histories have the same final operator,
but opposite and different second-order observables: `Ω(α) = C₁₀ = −Ω(β)`, with the entries
`1 ≠ −1` at `(e_{c::c::v}, e_v)`. -/
theorem starHist_omega_differ (c : Child b) :
    (∀ x y, uOmega (uIncs (K1 c) (starHistR c)) x y = -uOmega (uIncs (K1 c) (starHistL c)) x y) ∧
      uOmega (uIncs (K1 c) (starHistL c)) (UV.right c) UV.left = 𝟙 ∧
      uOmega (uIncs (K1 c) (starHistR c)) (UV.right c) UV.left = -𝟙 ∧
      uOmega (uIncs (K1 c) (starHistL c)) (UV.right c) UV.left ≠
        uOmega (uIncs (K1 c) (starHistR c)) (UV.right c) UV.left := by
  refine ⟨fun x y => by rw [starHistL_omega, starHistR_omega], ?_, ?_, ?_⟩
  · rw [starHistL_omega, C10_entry]
  · rw [starHistR_omega, C10_entry]
  · rw [starHistL_omega, starHistR_omega, C10_entry]
    exact one_ne_neg_one

/-! ## B2: the cross term of the composition law -/

/-- **Cross term of adjacent-star composition.**  `0 → L_left → K₁` is the concatenation of the
one-step histories `H₁ : 0 → L_left` and `H₂ : L_left → K₁`.  Both have `Ω = 0`, and the
composition law gives `Ω = [Δ_{H₂}, Δ_{H₁}] = [L_right, L_left] = C₁₀`. -/
theorem starHistL_cross (c : Child b) (x y : UV b) :
    uIncs (K1 c) (starHistL c) = appL (uIncs (K1 c) [Lleft c]) (uIncs (Lleft c) [uZero]) ∧
      uOmega (uIncs (K1 c) [Lleft c]) x y = 𝟘 ∧ uOmega (uIncs (Lleft c) [uZero]) x y = 𝟘 ∧
      ucomm (uSumL (uIncs (K1 c) [Lleft c])) (uSumL (uIncs (Lleft c) [uZero])) x y = C10 c x y := by
  refine ⟨rfl, uOmega_single _ x y, uOmega_single _ x y, ?_⟩
  rw [ucomm_congr (X' := Lright c) (Y' := Lleft c) (fun s t => ?_) (fun s t => ?_) x y,
    ucomm_Lright_Lleft]
  · show K1 c s t + -Lleft c s t + 𝟘 = Lright c s t
    rw [add_zero, K1_eq_add, add_comm (Lleft c s t), add_assoc, add_neg_cancel, add_zero]
  · show Lleft c s t + -𝟘 + 𝟘 = Lleft c s t
    rw [add_zero, neg_zero, add_zero]

/-- **The cross term is new historical information**: it is not the transport of any
first-star operator, whereas the first one-step history is the transport `K₀ = tr R_all`. -/
theorem starHistL_cross_new (c : Child b) :
    (∀ x y, Lleft c x y = tr (respR (fun _ => true)) x y) ∧
      ¬ ∃ X : Op b, ∀ x y,
        ucomm (uSumL (uIncs (K1 c) [Lleft c])) (uSumL (uIncs (Lleft c) [uZero])) x y = tr X x y :=
  ⟨fun x y => by rw [← K0_eq_Lleft c, K0_eq_tr], fun ⟨X, hX⟩ =>
    C10_not_transport c ⟨X, fun x y => by rw [← (starHistL_cross c x y).2.2.2, hX]⟩⟩

/-! ## Cross-term criteria (Map C) -/

/-- **Disjoint supports commute.**  If `X` is supported (rows and columns) on `S` and `Y` on `T`,
with `S ∩ T = ∅`, then `[X, Y] = 0` and in fact `XY = YX = 0`. -/
theorem ucomm_disjoint_support (S T : UV b → Bool) (hST : ∀ z, S z = true → T z = false)
    {X Y : UOp b} (hXr : ∀ z y, S z = false → X z y = 𝟘) (hXc : ∀ x z, S z = false → X x z = 𝟘)
    (hYr : ∀ z y, T z = false → Y z y = 𝟘) (hYc : ∀ x z, T z = false → Y x z = 𝟘)
    (x y : UV b) : umul X Y x y = 𝟘 ∧ umul Y X x y = 𝟘 ∧ ucomm X Y x y = 𝟘 := by
  have h1 : umul X Y x y = 𝟘 := sumU_eq_zero fun z => by
    cases hz : S z with
    | false => rw [hXc x z hz, zero_mul]
    | true => rw [hYr z y (hST z hz), mul_zero]
  have h2 : umul Y X x y = 𝟘 := sumU_eq_zero fun z => by
    cases hz : S z with
    | false => rw [hXr z y hz, mul_zero]
    | true => rw [hYc x z (hST z hz), zero_mul]
  refine ⟨h1, h2, ?_⟩
  show umul X Y x y + -umul Y X x y = 𝟘
  rw [h1, h2, neg_zero, add_zero]

/-- Vertices of the first star inside `UV b`. -/
def inLeftStar : UV b → Bool
  | UV.left => true
  | UV.mid _ => true
  | UV.right _ => false

/-- **Disjoint primitive edges do not imply commuting responses.**  The two adjacent stars have
disjoint primitive edge sets, and their supports meet exactly in the shared vertex `w`.  Yet
`[L_right, L_left] = C₁₀ ≠ 0`, with the entry `1` at `(e_{c::c::v}, e_v)`. -/
theorem edge_disjoint_not_commuting (c : Child b) :
    (∀ e : UE b, UE.isLeft e = true → (!UE.isLeft e) = false) ∧
      (∀ y, Lleft c (UV.right c) y = 𝟘) ∧
      (∀ x, (∀ a, incR c a ≠ x) → ∀ y, Lright c x y = 𝟘) ∧
      ucomm (Lright c) (Lleft c) (UV.right c) UV.left = 𝟙 := by
  refine ⟨fun e h => by rw [h]; rfl, fun y => Lleft_right c c y,
    fun x hx y => (Lright_outside c x hx y).1, ?_⟩
  rw [ucomm_Lright_Lleft, C10_entry]

/-- A nonzero entry of a transport comes from a nonzero entry of the local operator. -/
theorem tr_ne_zero_witness {X : Op b} {x y : UV b} (h : tr X x y ≠ 𝟘) : ∃ a a', X a a' ≠ 𝟘 := by
  cases x with
  | left =>
    cases y with
    | left => exact ⟨_, _, h⟩
    | mid _ => exact ⟨_, _, h⟩
    | right _ => exact absurd rfl h
  | mid _ =>
    cases y with
    | left => exact ⟨_, _, h⟩
    | mid _ => exact ⟨_, _, h⟩
    | right _ => exact absurd rfl h
  | right _ => exact absurd rfl h

/-- **Increments from the same center** (transported into `UV b`) commute iff the local
increments commute.  For center-retaining selections this is the local criterion
`commRR_nonzero_iff`: for nonempty `A`, `B`, `[tr R_A, tr R_B] ≠ 0 ↔ A ≠ B`. -/
theorem cross_same_center_iff {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true) :
    (∃ x y, ucomm (tr (respR A)) (tr (respR B)) x y ≠ 𝟘) ↔ A ≠ B := by
  rw [← commRR_nonzero_iff hA hB]
  constructor
  · intro ⟨x, y, h⟩
    rw [tr_comm] at h
    exact tr_ne_zero_witness h
  · intro ⟨u, w, h⟩
    exact ⟨incL u, incL w, by rw [tr_comm, tr_incL]; exact h⟩

end LocalStar
end
