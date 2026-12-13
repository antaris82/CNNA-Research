module

public import LocalStar.FTree
public import LocalStar.Kirchhoff

@[expose] public section

/-!
# Task 03 — B. Kirchhoff operator of a finite addressed subtree and local-to-global assembly

All operators live on the **ambient** addressed carrier `Word (Child b)`; vertex sums run over the
enumerated vertex list of the subtree `T`.  Every primitive edge has conductance `1`
(`conductance`, as in `LocalStar.Kirchhoff`).

* `inc e x` — signed incidence of the edge `e` (`+1` at its child end, `−1` at its parent end);
  `dE e U = U e.child − U e.parent` — the edge voltage (= the edge current, conductance `1`).
* `lapT T x y = Σ_{e ∈ E(T)} conductance · inc_e(x) inc_e(y)` — the Kirchhoff operator;
  `actT T U x = Σ_{y ∈ V} L_T(x, y) U(y)`.
* identities: `actT_eq` (current form), `green` (`Σ_x W(x) (L_T U)(x) = Σ_e d_eW d_eU`),
  `pair_self_eq_energy`, `lapT_symm`, `lapT_row_sum`, `energyT_nonneg`, `lapT_out_left`
  (rows/columns off `V` vanish), the exact **constant kernel** `energyT_eq_zero_iff` /
  `actT_eq_zero_iff` for a connected nonempty subtree, grounded positivity
  `energyT_grounded_pos`, the one-vertex case `lapT_singleton`.
* **Assembly** (`lapT_assembly`): `L_T = Σ_{v ∈ V} S_v`, where `S_v = starT T v` is the outward
  star at `v` restricted to the outgoing edges present in `T`.  `starOp_eq_starT` identifies `S_v`
  with the Task 01 local response `respR` (child selection = children present in `T`) carried to
  the ambient words by `embed v`.  `starT_support`: a star only touches its center and its
  present children.  `actT_assembly`: currents add over the stars meeting at a vertex.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-- Signed incidence of an ambient primitive edge. -/
def inc (e : Word.Edge (Child b)) (x : Word (Child b)) : QStar := pt e.child x + -pt e.parent x

/-- Edge voltage `U(child) − U(parent)`; with unit conductance it is also the edge current. -/
def dE (e : Word.Edge (Child b)) (U : Word (Child b) → QStar) : QStar := U e.child + -U e.parent

/-- **The Kirchhoff operator of `T`** (unit conductances), on the ambient addressed carrier. -/
def lapT (T : FTree b) (x y : Word (Child b)) : QStar :=
  sumL T.edges (fun e => conductance * (inc e x * inc e y))

/-- Action of the Kirchhoff operator on a potential (sum over the vertices of `T`). -/
def actT (T : FTree b) (U : Word (Child b) → QStar) (x : Word (Child b)) : QStar :=
  sumL T.verts (fun y => lapT T x y * U y)

/-- The edge bilinear form. -/
def ebilT (T : FTree b) (U W : Word (Child b) → QStar) : QStar :=
  sumL T.edges (fun e => dE e U * dE e W)

/-- **Dirichlet energy** `Σ_e (U_child − U_parent)²`. -/
def energyT (T : FTree b) (U : Word (Child b) → QStar) : QStar := ebilT T U U

/-- The vertex pairing over the vertices of `T`. -/
def pairT (T : FTree b) (U W : Word (Child b) → QStar) : QStar :=
  sumL T.verts (fun x => U x * W x)

theorem lapT_eq (T : FTree b) (x y : Word (Child b)) :
    lapT T x y = sumL T.edges (fun e => inc e x * inc e y) :=
  sumL_congr fun _ _ => one_mul _

theorem inc_out {e : Word.Edge (Child b)} {x : Word (Child b)} (h1 : x ≠ e.child)
    (h2 : x ≠ e.parent) : inc e x = 𝟘 := by
  unfold inc
  rw [pt_ne h1, pt_ne h2, neg_zero, add_zero]

/-- Pairing an incidence vector with a potential gives the edge voltage. -/
theorem inc_sum (T : FTree b) {e : Word.Edge (Child b)} (he : InL e T.edges)
    (U : Word (Child b) → QStar) : sumL T.verts (fun y => inc e y * U y) = dE e U := by
  unfold inc dE
  rw [sumL_congr (g := fun y => pt e.child y * U y + -(pt e.parent y * U y)) (fun y _ => by
    rw [right_distrib, neg_mul]), sumL_sub, sumL_pt_mem T.nodup (edge_child_mem he),
    sumL_pt_mem T.nodup (edge_parent_mem he)]

theorem inc_sum' (T : FTree b) {e : Word.Edge (Child b)} (he : InL e T.edges)
    (U : Word (Child b) → QStar) : sumL T.verts (fun y => U y * inc e y) = dE e U := by
  rw [sumL_congr (g := fun y => inc e y * U y) (fun y _ => mul_comm _ _)]
  exact inc_sum T he U

/-- **Current form** of the Kirchhoff action: `(L_T U)(x) = Σ_e inc_e(x) · d_e U`. -/
theorem actT_eq (T : FTree b) (U : Word (Child b) → QStar) (x : Word (Child b)) :
    actT T U x = sumL T.edges (fun e => inc e x * dE e U) := by
  unfold actT
  rw [sumL_congr (g := fun y => sumL T.edges (fun e => inc e x * (inc e y * U y))) (fun y _ => by
    rw [lapT_eq, ← sumL_mul_right]
    exact sumL_congr fun e _ => mul_assoc _ _ _), sumL_swap]
  refine sumL_congr fun e he => ?_
  rw [sumL_mul_left, inc_sum T he]

/-- **Green's identity** on the finite subtree. -/
theorem green (T : FTree b) (W U : Word (Child b) → QStar) :
    pairT T W (actT T U) = ebilT T W U := by
  unfold pairT
  rw [sumL_congr (g := fun x => sumL T.edges (fun e => W x * inc e x * dE e U)) (fun x _ => by
    rw [actT_eq, ← sumL_mul_left]
    exact sumL_congr fun e _ => (mul_assoc _ _ _).symm), sumL_swap]
  refine sumL_congr fun e he => ?_
  rw [sumL_mul_right, inc_sum' T he]

theorem pair_self_eq_energy (T : FTree b) (U : Word (Child b) → QStar) :
    pairT T U (actT T U) = energyT T U := green T U U

theorem ebilT_comm (T : FTree b) (U W : Word (Child b) → QStar) : ebilT T U W = ebilT T W U :=
  sumL_congr fun _ _ => mul_comm _ _

/-- Symmetry of the Kirchhoff operator. -/
theorem lapT_symm (T : FTree b) (x y : Word (Child b)) : lapT T x y = lapT T y x :=
  sumL_congr fun _ _ => by rw [mul_comm (inc _ x)]

/-- Operator symmetry with respect to the vertex pairing. -/
theorem actT_symm (T : FTree b) (U W : Word (Child b) → QStar) :
    pairT T W (actT T U) = pairT T U (actT T W) := by
  rw [green, green, ebilT_comm]

theorem dE_const (e : Word.Edge (Child b)) (t : QStar) : dE e (fun _ => t) = 𝟘 := add_neg_cancel t

/-- Constants are in the kernel. -/
theorem actT_const (T : FTree b) (t : QStar) (x : Word (Child b)) :
    actT T (fun _ => t) x = 𝟘 := by
  rw [actT_eq]
  exact sumL_eq_zero fun e _ => by rw [dE_const, mul_zero]

/-- **Zero row sums.** -/
theorem lapT_row_sum (T : FTree b) (x : Word (Child b)) : sumL T.verts (fun y => lapT T x y) = 𝟘 := by
  have h := actT_const T 𝟙 x
  unfold actT at h
  rw [← h]
  exact sumL_congr fun y _ => (mul_one _).symm

theorem lapT_col_sum (T : FTree b) (y : Word (Child b)) : sumL T.verts (fun x => lapT T x y) = 𝟘 := by
  rw [sumL_congr (g := fun x => lapT T y x) (fun x _ => lapT_symm T x y)]
  exact lapT_row_sum T y

theorem inc_off (T : FTree b) {x : Word (Child b)} (hx : ¬ InL x T.verts) {e : Word.Edge (Child b)}
    (he : InL e T.edges) : inc e x = 𝟘 :=
  inc_out (fun h => hx (h ▸ edge_child_mem he)) (fun h => hx (h ▸ edge_parent_mem he))

/-- Rows of `L_T` off the vertex set vanish. -/
theorem lapT_out_left (T : FTree b) {x : Word (Child b)} (hx : ¬ InL x T.verts) (y : Word (Child b)) :
    lapT T x y = 𝟘 := by
  rw [lapT_eq]
  exact sumL_eq_zero fun e he => by rw [inc_off T hx he, zero_mul]

theorem lapT_out_right (T : FTree b) (x : Word (Child b)) {y : Word (Child b)}
    (hy : ¬ InL y T.verts) : lapT T x y = 𝟘 := by
  rw [lapT_symm]
  exact lapT_out_left T hy x

theorem actT_out (T : FTree b) (U : Word (Child b) → QStar) {x : Word (Child b)}
    (hx : ¬ InL x T.verts) : actT T U x = 𝟘 :=
  sumL_eq_zero fun y _ => by rw [lapT_out_left T hx, zero_mul]

/-- The Kirchhoff action only depends on the potential at the vertices of `T`. -/
theorem actT_congr (T : FTree b) {U U' : Word (Child b) → QStar} (h : ∀ y, InL y T.verts → U y = U' y)
    (x : Word (Child b)) : actT T U x = actT T U' x :=
  sumL_congr fun y hy => by rw [h y hy]

theorem actT_add (T : FTree b) (U W : Word (Child b) → QStar) (x : Word (Child b)) :
    actT T (fun y => U y + W y) x = actT T U x + actT T W x := by
  unfold actT
  rw [← sumL_add]
  exact sumL_congr fun y _ => left_distrib _ _ _

theorem actT_smul (T : FTree b) (t : QStar) (U : Word (Child b) → QStar) (x : Word (Child b)) :
    actT T (fun y => t * U y) x = t * actT T U x := by
  unfold actT
  rw [← sumL_mul_left]
  exact sumL_congr fun y _ => mul_left_comm _ _ _

theorem actT_neg (T : FTree b) (U : Word (Child b) → QStar) (x : Word (Child b)) :
    actT T (fun y => -U y) x = -actT T U x := by
  unfold actT
  rw [← sumL_neg]
  exact sumL_congr fun y _ => mul_neg _ _

theorem actT_sub (T : FTree b) (U W : Word (Child b) → QStar) (x : Word (Child b)) :
    actT T (fun y => U y + -W y) x = actT T U x + -actT T W x := by
  rw [actT_add T U (fun y => -W y), actT_neg]

theorem actT_sumL {ι : Type} (T : FTree b) (l : List ι) (F : ι → Word (Child b) → QStar)
    (x : Word (Child b)) :
    actT T (fun y => sumL l (fun i => F i y)) x = sumL l (fun i => actT T (F i) x) := by
  unfold actT
  rw [← sumL_swap]
  exact sumL_congr fun y _ => (sumL_mul_left l _ _).symm

/-- Point potentials: `L_T δ_y = column y`. -/
theorem actT_pt (T : FTree b) {y : Word (Child b)} (hy : InL y T.verts) (x : Word (Child b)) :
    actT T (pt y) x = lapT T x y :=
  sumL_mul_pt T.nodup hy _

/-! ## Energy: nonnegativity, exact kernel, grounded positivity -/

theorem energyT_nonneg (T : FTree b) (U : Word (Child b) → QStar) : 𝟘 ≤ energyT T U :=
  sumL_nonneg fun _ _ => mul_self_nonneg _

theorem dE_zero_of_energy (T : FTree b) {U : Word (Child b) → QStar} (h : energyT T U = 𝟘) :
    ∀ e, InL e T.edges → dE e U = 𝟘 := fun e he =>
  eq_zero_of_mul_self_eq_zero (sumL_eq_zero_nonneg (fun _ _ => mul_self_nonneg _) h e he)

/-- Zero voltage on every edge forces a constant potential on the (connected) vertex set. -/
theorem const_of_dE_zero (T : FTree b) {U : Word (Child b) → QStar}
    (h : ∀ e, InL e T.edges → dE e U = 𝟘) : ∀ x, InL x T.verts → U x = U T.anchor := by
  intro x
  induction x with
  | nil =>
    intro hx
    obtain ⟨l, hl⟩ := T.desc [] hx
    rw [appL_eq_nil hl.symm]
  | cons c p ih =>
    intro hx
    match decEq (c :: p) T.anchor with
    | isTrue e => rw [e]
    | isFalse ne =>
      have hp := T.closed c p hx ne
      have he : InL (Word.edgeTo p c) T.edges := (mem_edges_iff T _).mpr ⟨hp, hx⟩
      have h0 : U (c :: p) + -U p = 𝟘 := h _ he
      rw [eq_of_add_neg_eq_zero h0, ih hp]

theorem dE_zero_of_const (T : FTree b) {U : Word (Child b) → QStar}
    (h : ∀ x, InL x T.verts → U x = U T.anchor) : ∀ e, InL e T.edges → dE e U = 𝟘 := fun e he => by
  unfold dE
  rw [h _ (edge_child_mem he), h _ (edge_parent_mem he), add_neg_cancel]

/-- **Exact kernel of the energy**: `E_T(U) = 0` iff `U` is constant on the vertices of `T`. -/
theorem energyT_eq_zero_iff (T : FTree b) (U : Word (Child b) → QStar) :
    energyT T U = 𝟘 ↔ ∀ x, InL x T.verts → U x = U T.anchor := by
  constructor
  · exact fun h => const_of_dE_zero T (dE_zero_of_energy T h)
  · intro h
    exact sumL_eq_zero fun e he => by rw [dE_zero_of_const T h e he, zero_mul]

/-- **Exact kernel of `L_T` on the carrier `V`**: `L_T U = 0` on `V` iff `U` is constant on `V`. -/
theorem actT_eq_zero_iff (T : FTree b) (U : Word (Child b) → QStar) :
    (∀ x, InL x T.verts → actT T U x = 𝟘) ↔ ∀ x, InL x T.verts → U x = U T.anchor := by
  constructor
  · intro h
    apply (energyT_eq_zero_iff T U).mp
    rw [← pair_self_eq_energy]
    exact sumL_eq_zero fun x hx => by rw [h x hx, mul_zero]
  · intro h x _
    rw [actT_congr T (U' := fun _ => U T.anchor) h, actT_const]

/-- Constant potentials agree at any two vertices once the energy vanishes. -/
theorem eq_of_energy_zero (T : FTree b) {U : Word (Child b) → QStar} (h : energyT T U = 𝟘)
    {x y : Word (Child b)} (hx : InL x T.verts) (hy : InL y T.verts) : U x = U y := by
  have h' := (energyT_eq_zero_iff T U).mp h
  rw [h' x hx, h' y hy]

/-- **Grounded positive definiteness**: grounding any vertex `g`, a potential that is nonzero
somewhere on `V` has positive energy. -/
theorem energyT_grounded_pos (T : FTree b) {U : Word (Child b) → QStar} {g x : Word (Child b)}
    (hg : InL g T.verts) (hU : U g = 𝟘) (hx : InL x T.verts) (hne : U x ≠ 𝟘) :
    𝟘 < energyT T U :=
  lt_of_le_of_ne (energyT_nonneg T U) (fun e => hne ((eq_of_energy_zero T e.symm hx hg).trans hU))

/-- The ungrounded form is only semidefinite: nonzero constants have zero energy. -/
theorem energyT_const (T : FTree b) (t : QStar) : energyT T (fun _ => t) = 𝟘 :=
  sumL_eq_zero fun e _ => by rw [dE_const, zero_mul]

/-- Energy of a sum. -/
theorem dE_add (e : Word.Edge (Child b)) (U W : Word (Child b) → QStar) :
    dE e (fun y => U y + W y) = dE e U + dE e W := by
  unfold dE
  rw [neg_add, add_add_add_comm]

theorem energyT_add (T : FTree b) (U W : Word (Child b) → QStar) :
    energyT T (fun y => U y + W y) = energyT T U + (𝟙 + 𝟙) * ebilT T U W + energyT T W := by
  unfold energyT ebilT
  rw [sumL_congr (g := fun e => dE e U * dE e U + (𝟙 + 𝟙) * (dE e U * dE e W) + dE e W * dE e W)
    (fun e _ => by rw [dE_add, add_mul_self]), sumL_add, sumL_add, sumL_mul_left]

/-! ## The one-vertex subtree -/

/-- A one-vertex subtree has no edges. -/
theorem edges_singleton (T : FTree b) {a : Word (Child b)} (h : T.verts = [a]) :
    ∀ e, ¬ InL e T.edges := by
  intro e he
  have hp := edge_parent_mem he
  have hc := edge_child_mem he
  rw [h] at hp hc
  have h1 : e.parent = a := hp.elim (fun x => x) (fun h => h.elim)
  have h2 : e.child = a := hc.elim (fun x => x) (fun h => h.elim)
  exact edge_child_ne_parent e (h2.trans h1.symm)

/-- **One-vertex case**: the Kirchhoff operator vanishes identically. -/
theorem lapT_singleton (T : FTree b) {a : Word (Child b)} (h : T.verts = [a]) (x y : Word (Child b)) :
    lapT T x y = 𝟘 :=
  sumL_eq_zero fun e he => absurd he (edges_singleton T h e)

/-- A finite sum over children is a list sum over their enumeration. -/
theorem sumC_eq_sumL (f : Child b → QStar) : sumC b f = sumL (Child.enum b) f :=
  (sumC_eq_fold b f).trans (sumL_eq_sumList _ _).symm

theorem sumL_sumC_swap {α : Type} (l : List α) (g : α → Child b → QStar) :
    sumL l (fun z => sumC b (fun c => g z c)) = sumC b (fun c => sumL l (fun z => g z c)) := by
  rw [sumC_eq_sumL, ← sumL_swap]
  exact sumL_congr fun z _ => sumC_eq_sumL _

/-! ## Local outward stars restricted to the subtree, and assembly -/

/-- Indicator of the child `c :: v` being present in `T`. -/
def present (T : FTree b) (v : Word (Child b)) (c : Child b) : Bool := memB (c :: v) T.verts

/-- **The outward star at `v`, restricted to the edges of `T`**, on the ambient carrier:
`Σ_{c : c :: v ∈ V} inc_{v→c::v}(x) · inc_{v→c::v}(y)` (unit conductance).  Absent children
contribute nothing. -/
def starT (T : FTree b) (v x y : Word (Child b)) : QStar :=
  sumC b (fun c => ind (present T v c) *
    (conductance * (inc (Word.edgeTo v c) x * inc (Word.edgeTo v c) y)))

theorem sumC_pt_child (c0 : Child b) (G : Child b → QStar) :
    sumC b (fun c => pt c c0 * G c) = G c0 := by
  rw [sumC_congr (g := fun c => delta c0 𝟙 c * G c) (fun c => by
    show pt c c0 * G c = delta c0 𝟙 c * G c
    match Child.decEq c c0 with
    | isTrue h => rw [h, pt_self, delta_self]
    | isFalse h => rw [pt_ne (fun e => h e.symm), delta_ne _ h])]
  exact sumC_delta_mul c0 G

theorem pt_cons_cons (c c0 : Child b) (v p : Word (Child b)) :
    pt (c :: v) (c0 :: p) = pt v p * pt c c0 := by
  match decEq p v with
  | isTrue hp =>
    rw [hp, pt_self, one_mul]
    match Child.decEq c0 c with
    | isTrue hc => rw [hc, pt_self, pt_self]
    | isFalse hc =>
      rw [pt_ne (fun e => hc (List.cons.inj e).1), pt_ne hc]
  | isFalse hp =>
    rw [pt_ne hp, zero_mul, pt_ne (fun e => hp (List.cons.inj e).2)]

theorem pt_cons_nil (c : Child b) (v : Word (Child b)) : pt (c :: v) [] = 𝟘 :=
  pt_ne (fun e => nomatch e)

/-- The parent-edge contribution of a listed word, re-expressed through star indices. -/
theorem parentEdge_sum (T : FTree b) (z : Word (Child b)) (G : Word.Edge (Child b) → QStar) :
    sumL (parentEdge T.verts z) G =
      sumL T.verts (fun v => sumC b (fun c => pt (c :: v) z * G (Word.edgeTo v c))) := by
  cases z with
  | nil =>
    rw [sumL_eq_zero (fun v _ => sumC_eq_zero (fun c => by rw [pt_cons_nil, zero_mul]))]
    rfl
  | cons c0 p =>
    rw [sumL_congr (g := fun v => pt p v * G (Word.edgeTo v c0)) (fun v _ => by
      rw [sumC_congr (g := fun c => pt v p * (pt c c0 * G (Word.edgeTo v c))) (fun c => by
        rw [pt_cons_cons, mul_assoc]), sumC_mul_left, sumC_pt_child, pt_comm]),
      sumL_pt T.nodup]
    show sumL (match memB p T.verts with | true => [Word.edgeTo p c0] | false => []) G = _
    cases memB p T.verts with
    | true => exact (add_zero _).trans (one_mul _).symm
    | false => exact (zero_mul _).symm

/-- **Local-to-global assembly**: on the common ambient carrier,
`L_T(x, y) = Σ_{v ∈ V} S_v(x, y)` where `S_v` is the outward star at `v` restricted to the
outgoing edges present in `T`.  Every edge of `T` is counted exactly once, by its parent. -/
theorem lapT_assembly (T : FTree b) (x y : Word (Child b)) :
    lapT T x y = sumL T.verts (fun v => starT T v x y) := by
  unfold lapT
  rw [sumL_edges, sumL_congr (fun z _ => parentEdge_sum T z _), sumL_swap]
  refine sumL_congr fun v _ => ?_
  unfold starT
  rw [sumL_sumC_swap]
  exact sumC_congr fun c => sumL_pt T.nodup (c :: v) _

/-- A restricted star only touches its center and its children: off those addresses its rows
vanish. -/
theorem starT_support (T : FTree b) {v x : Word (Child b)} (h1 : x ≠ v) (h2 : ∀ c, x ≠ c :: v)
    (y : Word (Child b)) : starT T v x y = 𝟘 :=
  sumC_eq_zero fun c => by
    rw [inc_out (e := Word.edgeTo v c) (h2 c) h1, zero_mul, mul_zero, mul_zero]

/-- A star whose center is a leaf of `T` (no present child) contributes nothing. -/
theorem starT_leaf (T : FTree b) {v : Word (Child b)} (h : ∀ c, ¬ InL (c :: v) T.verts)
    (x y : Word (Child b)) : starT T v x y = 𝟘 :=
  sumC_eq_zero fun c => by
    show ind (memB (c :: v) T.verts) * _ = 𝟘
    rw [memB_false (h c), ind_false, zero_mul]

/-- The Kirchhoff current delivered at `x` by the restricted star at `v`. -/
def starCurrent (T : FTree b) (v : Word (Child b)) (U : Word (Child b) → QStar) (x : Word (Child b)) :
    QStar :=
  sumC b (fun c => ind (present T v c) * (inc (Word.edgeTo v c) x * dE (Word.edgeTo v c) U))

theorem starT_act (T : FTree b) {v : Word (Child b)} (hv : InL v T.verts) (U : Word (Child b) → QStar)
    (x : Word (Child b)) : sumL T.verts (fun y => starT T v x y * U y) = starCurrent T v U x := by
  unfold starT starCurrent
  rw [sumL_congr (g := fun y => sumC b (fun c => ind (present T v c) *
    (inc (Word.edgeTo v c) x * (inc (Word.edgeTo v c) y * U y)))) (fun y _ => by
      rw [← sumC_mul_right]
      refine sumC_congr fun c => ?_
      show ind (present T v c) * (𝟙 * (inc (Word.edgeTo v c) x * inc (Word.edgeTo v c) y)) * U y = _
      rw [one_mul, mul_assoc, mul_assoc]), sumL_sumC_swap]
  refine sumC_congr fun c => ?_
  rw [sumL_mul_left, sumL_mul_left]
  cases hp : present T v c with
  | false => rw [ind_false, zero_mul, zero_mul]
  | true =>
    have hc : InL (c :: v) T.verts := (memB_iff _ _).mp hp
    rw [inc_sum T ((mem_edges_iff T _).mpr ⟨hv, hc⟩)]

/-- **Current conservation / assembly of currents**: the Kirchhoff current of `T` at any address
is the sum of the currents delivered there by the restricted outward stars. -/
theorem actT_assembly (T : FTree b) (U : Word (Child b) → QStar) (x : Word (Child b)) :
    actT T U x = sumL T.verts (fun v => starCurrent T v U x) := by
  unfold actT
  rw [sumL_congr (g := fun y => sumL T.verts (fun v => starT T v x y * U y)) (fun y _ => by
    rw [lapT_assembly]; exact (sumL_mul_right _ _ _).symm), sumL_swap]
  exact sumL_congr fun v hv => starT_act T hv U x

/-- Potentials of adjacent local stars agree on their overlap: the shared vertex `c :: v` is the
leaf `c` of the star at `v` and the center of the star at `c :: v`. -/
theorem potentials_agree_overlap (U : Word (Child b) → QStar) (v : Word (Child b)) (c : Child b) :
    U (embed v (LV.leaf c)) = U (embed (c :: v) LV.center) := rfl

/-- **Net current conservation**: the currents of `T` sum to zero. -/
theorem net_current_zero (T : FTree b) (U : Word (Child b) → QStar) :
    sumL T.verts (fun x => actT T U x) = 𝟘 := by
  unfold actT
  rw [sumL_swap]
  exact sumL_eq_zero fun y _ => by rw [sumL_mul_right, lapT_col_sum, zero_mul]

/-! ## Independence of the enumeration -/

/-- **Enumeration invariance**: two enumerations of the same addressed vertex set give the same
Kirchhoff operator. -/
theorem lapT_congr_verts {T T' : FTree b} (h : ∀ x, InL x T.verts ↔ InL x T'.verts)
    (x y : Word (Child b)) : lapT T x y = lapT T' x y :=
  sumL_perm (edges_nodup T) (edges_nodup T') (mem_edges_congr h) _

theorem actT_congr_verts {T T' : FTree b} (h : ∀ x, InL x T.verts ↔ InL x T'.verts)
    (U : Word (Child b) → QStar) (x : Word (Child b)) : actT T U x = actT T' U x := by
  unfold actT
  rw [sumL_perm T.nodup T'.nodup h]
  exact sumL_congr fun y _ => by rw [lapT_congr_verts h]

theorem energyT_congr_verts {T T' : FTree b} (h : ∀ x, InL x T.verts ↔ InL x T'.verts)
    (U : Word (Child b) → QStar) : energyT T U = energyT T' U :=
  sumL_perm (edges_nodup T) (edges_nodup T') (mem_edges_congr h) _

end FTree

end LocalStar
end
