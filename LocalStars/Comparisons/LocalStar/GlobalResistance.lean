module

public import LocalStar.DepthGeometry
public import LocalStar.FreeTrace
public import TreeFoundation.InfiniteRays

@[expose] public section

/-!
# Task 19 — global effective resistance on the infinite addressed word tree

The underlying network is the fixed ordinary word tree `Word (Child b)` with unit conductance on
every primitive edge (no shunts, wiring or identifications).  Nothing here redefines the finite
electrical theory: the finite resistance is the existing `FTree.effR` (inverse two-port DtN
conductance) and its total version `FTree.bdR` (zero on the diagonal).

* **Diagonal.** `effR_self`: the raw finite `effR T p p` is `𝟘` (singleton terminal set ⇒ zero
  DtN response, and the Foundation field law `inv 𝟘 = 𝟘`), hence `bdR_eq_effR`: `bdR` and `effR`
  agree on all vertex pairs of `T`.
* **Subtree independence.** `bdR_lca` (total LCA formula, diagonal included), `effR_independent`
  (distinct endpoints, arbitrary subtrees and anchors), `bdR_independent` (total),
  `effR_independent_total` (raw `effR`, diagonal included).
* **Canonical hull and global resistance.** `pairHull p q := hullOf [p, q]` (root-anchored);
  `globalR p q := (pairHull p q).bdR p q`; `globalR_eq_bdR` / `globalR_eq_effR`: agreement with
  every finite subtree containing `p` and `q`.
* **Path.** `lcaPath`: the explicit up/down walk through the LCA; it lies in every finite subtree
  containing the endpoints (`lcaPath_sub`).  `nodup_walk_edges_iff`: a duplicate-free walk from
  `p` to `q` uses exactly the separating edges, so all such walks have the same edge set
  (`nodup_walk_same_edges`) — the unique path.  `globalR_eq_path_length`: `globalR` is its number
  of edges; `globalR_lca`, `globalR_depth`: LCA/depth formulas.
* **Metric.** `globalR_nonneg`, `globalR_self`, `globalR_eq_zero_iff`, `globalR_symm`,
  `globalR_triangle` (edge-separation indicators), `globalR_ge_one` (uniform discreteness),
  `ball_singleton`; `globalR_not_ultrametric` (needs one child symbol).
* **Cauchy structure.** `GCauchy` / `GCauchyMod` / `GConverges`; every Cauchy sequence is
  eventually constant and converges to its eventual value (`gcauchy_iff_eventually_const`,
  `gcauchy_converges`, `gcauchyMod_converges`); Cauchy sequences modulo `GEquiv` are represented
  by constant sequences, two constants being equivalent iff equal (`gcauchy_equiv_const`,
  `const_equiv_iff`).
* **Rays.** consecutive ray prefixes are at resistance `𝟙` (`globalR_prefix_succ`); the prefix
  sequence of a ray is not Cauchy and converges to no vertex (`prefix_not_gcauchy`,
  `prefix_not_converges`).
* **Schur.** `globalR_schur`: `globalR p q = inv (schurSeq (lapT T) l p p)` for every valid
  elimination schedule retaining `{p, q}` in every finite subtree containing `p` and `q`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

open TreeN (PathLE)

variable {b : TreeN}

/-! ## The diagonal of the raw finite resistance -/

/-- On the diagonal, the two-port terminal set `pairB p p` is the singleton `{p}`. -/
theorem pairB_self_only (p x : Word (Child b)) (hx : pairB p p x = true) : x = p := by
  cases h : decide (x = p) with
  | true => exact of_decide_eq_true h
  | false =>
    have hx' : (decide (x = p) || decide (x = p)) = true := hx
    rw [h] at hx'
    exact nomatch hx'

/-- **The raw finite effective resistance vanishes on the diagonal**: the singleton terminal set
has zero DtN response, and the field law `inv 𝟘 = 𝟘` applies. -/
theorem effR_self (T : FTree b) {p : Word (Child b)} (hp : InL p T.verts) : effR T p p = 𝟘 := by
  show inv (dtnMat T (pairB p p) p p) = 𝟘
  rw [dtnMat_singleton T hp (pairB_p p p) (fun x _ hx => pairB_self_only p x hx)]
  exact TField.inv_zero

/-- `bdR` and the raw `effR` agree on all vertex pairs of `T` (diagonal included). -/
theorem bdR_eq_effR (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts) :
    bdR T p q = effR T p q := by
  cases decEq p q with
  | isTrue e => rw [← e, bdR_self, effR_self T hp]
  | isFalse n => exact bdR_ne T n

/-! ## Subtree independence -/

/-- **Total LCA formula** in an arbitrary finite subtree, the diagonal included:
`bdR T u v = depth a + depth a'` for the LCA decomposition `u = a ++ m`, `v = a' ++ m`. -/
theorem bdR_lca (T : FTree b) {u v a a' m : Word (Child b)} (hu : InL u T.verts)
    (hv : InL v T.verts) (h : DivergeAt u v a a' m) : bdR T u v = depthQ a + depthQ a' := by
  cases decEq u v with
  | isTrue e =>
    rw [e, bdR_self]
    rw [e] at h
    obtain ⟨_, ha, ha'⟩ := lca_unique h (lca_self v)
    rw [ha, ha']
    show (𝟘 : QStar) = 𝟘 + 𝟘
    exact (add_zero _).symm
  | isFalse n =>
    rw [bdR_ne T n]
    have hu' : InL (appL a m) T.verts := h.left ▸ hu
    have hv' : InL (appL a' m) T.verts := h.right ▸ hv
    have hne : appL a m ≠ appL a' m := fun e => n (h.left.trans (e.trans h.right.symm))
    have e := effR_lca T hu' hv' hne h.div
    rw [← h.left, ← h.right] at e
    exact e

/-- **R1. Finite-subtree independence** (distinct endpoints): any two finite connected subtrees
`S`, `T` (arbitrary anchors, no inclusion assumed) containing `p ≠ q` give the same effective
resistance. -/
theorem effR_independent (S T : FTree b) {p q : Word (Child b)} (hpS : InL p S.verts)
    (hqS : InL q S.verts) (hpT : InL p T.verts) (hqT : InL q T.verts) (hpq : p ≠ q) :
    S.effR p q = T.effR p q := by
  obtain ⟨a, a', m, h⟩ := lca_exists p q
  rw [← bdR_ne S hpq, ← bdR_ne T hpq, bdR_lca S hpS hqS h, bdR_lca T hpT hqT h]

/-- **R2. Total finite-subtree independence** (the diagonal included). -/
theorem bdR_independent (S T : FTree b) {p q : Word (Child b)} (hpS : InL p S.verts)
    (hqS : InL q S.verts) (hpT : InL p T.verts) (hqT : InL q T.verts) :
    S.bdR p q = T.bdR p q := by
  obtain ⟨a, a', m, h⟩ := lca_exists p q
  rw [bdR_lca S hpS hqS h, bdR_lca T hpT hqT h]

/-- Subtree independence of the raw `effR`, the diagonal included. -/
theorem effR_independent_total (S T : FTree b) {p q : Word (Child b)} (hpS : InL p S.verts)
    (hqS : InL q S.verts) (hpT : InL p T.verts) (hqT : InL q T.verts) :
    S.effR p q = T.effR p q := by
  rw [← bdR_eq_effR S hpS, ← bdR_eq_effR T hpT]
  exact bdR_independent S T hpS hqS hpT hqT

/-! ## The canonical root-anchored pair hull -/

/-- **The canonical pair hull**: the root-anchored hull `hullOf [p, q]` (all words on the root
paths to `p` and `q`). -/
def pairHull (p q : Word (Child b)) : FTree b := hullOf [p, q] ⟨p, Or.inl rfl⟩

theorem pairHull_anchor (p q : Word (Child b)) : (pairHull p q).anchor = [] := rfl

theorem mem_pairHull (p q x : Word (Child b)) :
    InL x (pairHull p q).verts ↔ Word.IsDesc x p ∨ Word.IsDesc x q := by
  rw [pairHull, mem_hullOf]
  constructor
  · intro ⟨t, ht, hd⟩
    cases ht with
    | inl e => rw [← e]; exact Or.inl hd
    | inr ht =>
      cases ht with
      | inl e => rw [← e]; exact Or.inr hd
      | inr ht => exact ht.elim
  · intro h
    cases h with
    | inl hd => exact ⟨p, Or.inl rfl, hd⟩
    | inr hd => exact ⟨q, Or.inr (Or.inl rfl), hd⟩

theorem pairHull_left (p q : Word (Child b)) : InL p (pairHull p q).verts :=
  hullOf_contains _ _ (Or.inl rfl)

theorem pairHull_right (p q : Word (Child b)) : InL q (pairHull p q).verts :=
  hullOf_contains _ _ (Or.inr (Or.inl rfl))

theorem pairHull_root (p q : Word (Child b)) : InL [] (pairHull p q).verts :=
  hullOf_root _ _

/-- Every ancestor of `p` or of `q` belongs to the pair hull. -/
theorem pairHull_ancestor {p q x : Word (Child b)} (h : Word.IsDesc x p ∨ Word.IsDesc x q) :
    InL x (pairHull p q).verts := (mem_pairHull p q x).mpr h

/-- Minimality among root-anchored subtrees: every finite subtree containing the root, `p` and `q`
contains the pair hull. -/
theorem pairHull_minimal {p q : Word (Child b)} {T : FTree b} (hr : InL [] T.verts)
    (hp : InL p T.verts) (hq : InL q T.verts) : ∀ x, InL x (pairHull p q).verts → InL x T.verts :=
  hullOf_minimal _ _ hr fun x hx => by
    cases hx with
    | inl e => rw [e]; exact hp
    | inr hx =>
      cases hx with
      | inl e => rw [e]; exact hq
      | inr hx => exact hx.elim

/-! ## The explicit path through the lowest common ancestor -/

/-- The explicit walk `a ++ m → m → a' ++ m` through the lowest common ancestor `m`. -/
def lcaPath (a a' m : Word (Child b)) : List (Word.Edge (Child b)) := appL (upE m a) (downE m a')

theorem lcaPath_walk {p q a a' m : Word (Child b)} (h : DivergeAt p q a a' m) :
    Word.Walk p q (lcaPath a a' m) := by
  rw [h.left, h.right]
  exact Word.Walk.append (walk_upE m a) (walk_downE m a')

theorem lcaPath_nodup {p q a a' m : Word (Child b)} (h : DivergeAt p q a a' m) :
    NodupL (lcaPath a a' m) :=
  nodup_appL_of_disj _ _ (nodup_upE m a) (nodup_downE m a') (upE_downE_disjoint h.div)

theorem lcaPath_count (a a' m : Word (Child b)) :
    sumL (lcaPath a a' m) (fun _ => 𝟙) = depthQ a + depthQ a' := by
  unfold lcaPath
  rw [sumL_appL, sum_upE, sum_downE]

/-- **The path lies in every finite subtree containing its endpoints** (arbitrary anchor). -/
theorem lcaPath_sub (T : FTree b) {p q a a' m : Word (Child b)} (hp : InL p T.verts)
    (hq : InL q T.verts) (h : DivergeAt p q a a' m) :
    ∀ e, InL e (lcaPath a a' m) → InL e T.edges := by
  have hu : InL (appL a m) T.verts := h.left ▸ hp
  have hv : InL (appL a' m) T.verts := h.right ▸ hq
  have hm := lca_below_anchor T hu hv h.div
  intro e he
  cases inL_appL_cases _ _ he with
  | inl h1 =>
    obtain ⟨x, c, a2, ha, he⟩ := mem_upE m a h1
    exact path_edges_mem T hm hu ha he
  | inr h2 =>
    obtain ⟨x, c, a2, ha, he⟩ := mem_downE m a' h2
    exact path_edges_mem T hm hv ha he

/-- **Edges of a duplicate-free walk**: a duplicate-free walk from `p` to `q` traverses exactly
the edges separating `p` from `q`. -/
theorem nodup_walk_edges_iff {p q : Word (Child b)} {es : List (Word.Edge (Child b))}
    (hw : Word.Walk p q es) (hnd : NodupL es) (e : Word.Edge (Child b)) :
    InL e es ↔ sepB p q e = true :=
  ⟨fun he => nodup_walk_sep hw hnd he, fun hs => walk_crosses_sep hw hs⟩

/-- **Uniqueness of the primitive path**: any two duplicate-free walks from `p` to `q` have the
same edges. -/
theorem nodup_walk_same_edges {p q : Word (Child b)} {es fs : List (Word.Edge (Child b))}
    (hw : Word.Walk p q es) (hnd : NodupL es) (hw' : Word.Walk p q fs) (hnd' : NodupL fs)
    (e : Word.Edge (Child b)) : InL e es ↔ InL e fs :=
  (nodup_walk_edges_iff hw hnd e).trans (nodup_walk_edges_iff hw' hnd' e).symm

/-- A duplicate-free closed walk is empty. -/
theorem nodup_walk_self {p : Word (Child b)} {es : List (Word.Edge (Child b))}
    (hw : Word.Walk p p es) (hnd : NodupL es) : es = [] := by
  cases es with
  | nil => rfl
  | cons e rest => exact (Word.no_cycle hw hnd).elim

/-! ## The canonical global resistance -/

/-- **The global effective resistance** on all vertices of the infinite word tree: the total
finite resistance `bdR` measured in the canonical pair hull. -/
def globalR (p q : Word (Child b)) : QStar := (pairHull p q).bdR p q

/-- **R4. Global/finite compatibility**: `globalR` agrees with the total finite resistance of
every finite subtree containing `p` and `q` (arbitrary anchor; diagonal included). -/
theorem globalR_eq_bdR (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts)
    (hq : InL q T.verts) : globalR p q = T.bdR p q :=
  bdR_independent _ T (pairHull_left p q) (pairHull_right p q) hp hq

/-- Agreement with the raw finite `effR` of every finite subtree containing `p` and `q`
(no distinctness assumption is needed, by `effR_self`). -/
theorem globalR_eq_effR (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts)
    (hq : InL q T.verts) : globalR p q = T.effR p q := by
  rw [globalR_eq_bdR T hp hq, bdR_eq_effR T hp]

/-- **R5. Exact LCA formula**, the diagonal included. -/
theorem globalR_lca {p q a a' m : Word (Child b)} (h : DivergeAt p q a a' m) :
    globalR p q = depthQ a + depthQ a' :=
  bdR_lca _ (pairHull_left p q) (pairHull_right p q) h

theorem depth_identity (x y z : QStar) : x + z + (y + z) + -((𝟙 + 𝟙) * z) = x + y := by
  rw [two_mul', add_add_add_comm, add_sub_cancel_right]

/-- **Depth formula**: `globalR p q = depth p + depth q − 2 depth(LCA)`. -/
theorem globalR_depth {p q a a' m : Word (Child b)} (h : DivergeAt p q a a' m) :
    globalR p q = depthQ p + depthQ q + -((𝟙 + 𝟙) * depthQ m) := by
  rw [globalR_lca h, h.left, h.right, depthQ_appL, depthQ_appL, depth_identity]

/-- **R6. Effective resistance = graph distance**: for every duplicate-free ambient walk from `p`
to `q` (the unique primitive path, `nodup_walk_same_edges`), `globalR p q` is its number of
edges. -/
theorem globalR_eq_path_length {p q : Word (Child b)} {es : List (Word.Edge (Child b))}
    (hw : Word.Walk p q es) (hnd : NodupL es) : globalR p q = sumL es (fun _ => 𝟙) := by
  obtain ⟨a, a', m, h⟩ := lca_exists p q
  rw [globalR_lca h, ← lcaPath_count a a' m]
  exact sumL_perm (lcaPath_nodup h) hnd
    (nodup_walk_same_edges (lcaPath_walk h) (lcaPath_nodup h) hw hnd) _

/-! ## Metric laws -/

/-- **M2.** -/
theorem globalR_self (p : Word (Child b)) : globalR p p = 𝟘 := bdR_self _ p

/-- **M1.** -/
theorem globalR_nonneg (p q : Word (Child b)) : 𝟘 ≤ globalR p q :=
  bdR_nonneg _ (pairHull_left p q) (pairHull_right p q)

/-- **M3.** -/
theorem globalR_eq_zero_iff (p q : Word (Child b)) : globalR p q = 𝟘 ↔ p = q :=
  bdR_eq_zero_iff _ (pairHull_left p q) (pairHull_right p q)

/-- **M4.** -/
theorem globalR_symm (p q : Word (Child b)) : globalR p q = globalR q p := by
  obtain ⟨a, a', m, h⟩ := lca_exists p q
  rw [globalR_lca h, globalR_lca (lca_symm h), add_comm]

theorem seriesR_self (T : FTree b) (p : Word (Child b)) : seriesR T p p = 𝟘 :=
  sumL_eq_zero fun e _ => by
    show (sep p e + -sep p e) * (sep p e + -sep p e) = 𝟘
    rw [add_neg_cancel, zero_mul]

/-- The total finite resistance is the edge-separation count (diagonal included). -/
theorem bdR_eq_seriesR (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts)
    (hq : InL q T.verts) : bdR T p q = seriesR T p q := by
  cases decEq p q with
  | isTrue e => rw [← e, bdR_self, seriesR_self]
  | isFalse n => rw [bdR_ne T n, effR_eq_seriesR T hp hq n]

theorem le_zero_add_one : (𝟙 : QStar) ≤ 𝟘 + 𝟙 := by rw [zero_add]; exact TOField.le_refl _

theorem le_one_add_zero : (𝟙 : QStar) ≤ 𝟙 + 𝟘 := by rw [add_zero]; exact TOField.le_refl _

theorem zero_le_zero_add_zero : (𝟘 : QStar) ≤ 𝟘 + 𝟘 := by rw [add_zero]; exact TOField.le_refl _

/-- Boolean exclusive or, the shape of the separation indicator `sepB`. -/
def xorB (x y : Bool) : Bool := (x && !y) || (!x && y)

/-- Triangle inequality of exclusive-or indicators. -/
theorem ind_xorB_triangle : (x y z : Bool) →
    ind (K := QStar) (xorB x z) ≤ ind (xorB x y) + ind (xorB y z)
  | false, false, false => zero_le_zero_add_zero
  | false, false, true => le_zero_add_one
  | false, true, false => two_pos
  | false, true, true => le_one_add_zero
  | true, false, false => le_one_add_zero
  | true, false, true => two_pos
  | true, true, false => le_zero_add_one
  | true, true, true => zero_le_zero_add_zero

/-- Pointwise triangle inequality of edge-separation indicators. -/
theorem ind_sepB_triangle (p q r : Word (Child b)) (e : Word.Edge (Child b)) :
    ind (K := QStar) (sepB p r e) ≤ ind (sepB p q e) + ind (sepB q r e) :=
  ind_xorB_triangle (belowB e.child p) (belowB e.child q) (belowB e.child r)

/-- **M5. Triangle inequality** for arbitrary words (no common-depth assumption). -/
theorem globalR_triangle (p q r : Word (Child b)) : globalR p r ≤ globalR p q + globalR q r := by
  let T : FTree b := hullOf [p, q, r] ⟨p, Or.inl rfl⟩
  have hp : InL p T.verts := hullOf_contains _ _ (Or.inl rfl)
  have hq : InL q T.verts := hullOf_contains _ _ (Or.inr (Or.inl rfl))
  have hr : InL r T.verts := hullOf_contains _ _ (Or.inr (Or.inr (Or.inl rfl)))
  rw [globalR_eq_bdR T hp hr, globalR_eq_bdR T hp hq, globalR_eq_bdR T hq hr,
    bdR_eq_seriesR T hp hr, bdR_eq_seriesR T hp hq, bdR_eq_seriesR T hq hr, seriesR_eq_count,
    seriesR_eq_count, seriesR_eq_count, ← sumL_add]
  exact sumL_le fun e _ => ind_sepB_triangle p q r e

/-- **R11. Unit lower bound**: distinct vertices are at global resistance at least `1`. -/
theorem globalR_ge_one {p q : Word (Child b)} (hpq : p ≠ q) : 𝟙 ≤ globalR p q := by
  rw [globalR_eq_effR (pairHull p q) (pairHull_left p q) (pairHull_right p q)]
  exact effR_ge_one _ (pairHull_left p q) (pairHull_right p q) hpq

theorem eq_of_globalR_lt_one {p q : Word (Child b)} (h : globalR p q < 𝟙) : p = q := by
  cases decEq p q with
  | isTrue e => exact e
  | isFalse n => exact absurd h (not_lt_of_le (globalR_ge_one n))

/-- **Uniform discreteness**: every open resistance ball of positive radius at most `1` around
`p` is `{p}`. -/
theorem ball_singleton (p : Word (Child b)) {rho : QStar} (hpos : 𝟘 < rho) (hrho : rho ≤ 𝟙)
    (q : Word (Child b)) : globalR p q < rho ↔ q = p :=
  ⟨fun h => (eq_of_globalR_lt_one (lt_of_lt_of_le h hrho)).symm,
   fun e => by rw [e, globalR_self]; exact hpos⟩

/-- For a nonempty alphabet the global metric is **not** an ultrametric: the ancestor chain
`[] — [c] — [c, c]` has distances `1, 1, 2`. -/
theorem globalR_root_child (c : Child b) : globalR [] [c] = 𝟙 := by
  rw [globalR_lca (lca_root [c])]
  show (𝟘 : QStar) + (𝟙 + 𝟘) = 𝟙
  rw [zero_add, add_zero]

theorem globalR_parent_child (u : Word (Child b)) (c : Child b) : globalR u (c :: u) = 𝟙 := by
  rw [globalR_lca (show DivergeAt u (c :: u) [] [c] u from ⟨rfl, rfl, diverge_nil_left [c]⟩)]
  show (𝟘 : QStar) + (𝟙 + 𝟘) = 𝟙
  rw [zero_add, add_zero]

theorem globalR_root_chain (c : Child b) : globalR [] [c, c] = 𝟙 + 𝟙 := by
  rw [globalR_lca (lca_root [c, c])]
  show (𝟘 : QStar) + (𝟙 + (𝟙 + 𝟘)) = 𝟙 + 𝟙
  rw [zero_add, add_zero]

theorem one_lt_two : (𝟙 : QStar) < 𝟙 + 𝟙 := lt_add_of_pos_right zero_lt_one

/-- **REFUTED: unrestricted ultrametric inequality** (for any alphabet with a child symbol `c`). -/
theorem globalR_not_ultrametric (c : Child b) :
    ¬ ∀ p q r : Word (Child b), globalR p r ≤ globalR p q ∨ globalR p r ≤ globalR q r := by
  intro h
  have h1 := h [] [c] [c, c]
  rw [globalR_root_chain, globalR_root_child,
    show globalR [c] [c, c] = 𝟙 from globalR_parent_child [c] c] at h1
  cases h1 with
  | inl h1 => exact not_lt_of_le h1 one_lt_two
  | inr h1 => exact not_lt_of_le h1 one_lt_two

/-- Distinct siblings below a common ancestor `u` are at resistance `2`. -/
theorem globalR_siblings (u : Word (Child b)) {c d : Child b} (hcd : c ≠ d) :
    globalR (c :: u) (d :: u) = 𝟙 + 𝟙 := by
  rw [globalR_lca (show DivergeAt (c :: u) (d :: u) [c] [d] u from
    ⟨rfl, rfl, diverge_last (p := []) (p' := []) hcd⟩)]
  show (𝟙 + 𝟘 : QStar) + (𝟙 + 𝟘) = 𝟙 + 𝟙
  rw [add_zero]

/-! ## Arity zero -/

/-- For `b = 0` the only vertex is the root. -/
theorem word_arity_zero (w : Word (Child TreeN.zero)) : w = [] := by
  cases w with
  | nil => rfl
  | cons c _ => exact (Child.zero_empty c).elim

theorem globalR_arity_zero (p q : Word (Child TreeN.zero)) : globalR p q = 𝟘 := by
  rw [word_arity_zero p, word_arity_zero q, globalR_self]

/-! ## Schur compatibility -/

/-- **Schur compatibility**: in every finite subtree `T` containing `p` and `q`, and for every
valid elimination schedule `l` of the complement of `{p, q}`, the inverse of the reduced diagonal
entry is the global resistance (the diagonal `p = q` included). -/
theorem globalR_schur (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts)
    (hq : InL q T.verts) {l : List (Word (Child b))} (hl : ValidSchedule T (pairB p q) l) :
    globalR p q = inv (schurSeq (lapT T) l p p) := by
  rw [effR_preserved T hp hl, globalR_eq_effR T hp hq]

/-! ## Cauchy sequences and completeness -/

/-- Proposition-level Cauchy condition for a sequence of vertices under `globalR`. -/
def GCauchy (f : TreeN → Word (Child b)) : Prop :=
  ∀ eps : QStar, 𝟘 < eps → ∃ N : TreeN, ∀ i j, PathLE N i → PathLE N j → globalR (f i) (f j) < eps

/-- Cauchy condition with an explicit modulus `mu`. -/
def GCauchyMod (f : TreeN → Word (Child b)) (mu : QStar → TreeN) : Prop :=
  ∀ eps : QStar, 𝟘 < eps → ∀ i j, PathLE (mu eps) i → PathLE (mu eps) j → globalR (f i) (f j) < eps

/-- Convergence of a sequence of vertices to a vertex `L` under `globalR`. -/
def GConverges (f : TreeN → Word (Child b)) (L : Word (Child b)) : Prop :=
  ∀ eps : QStar, 𝟘 < eps → ∃ N : TreeN, ∀ i, PathLE N i → globalR (f i) L < eps

/-- Eventual constancy with value `L`. -/
def EventuallyConst (f : TreeN → Word (Child b)) (L : Word (Child b)) : Prop :=
  ∃ N : TreeN, ∀ i, PathLE N i → f i = L

/-- Equivalence of vertex sequences (the relation used to form a Cauchy completion). -/
def GEquiv (f g : TreeN → Word (Child b)) : Prop :=
  ∀ eps : QStar, 𝟘 < eps → ∃ N : TreeN, ∀ i, PathLE N i → globalR (f i) (g i) < eps

/-- **C2. Eventual constancy** of every Cauchy sequence (tolerance `1`). -/
theorem gcauchy_eventually_const {f : TreeN → Word (Child b)} (hf : GCauchy f) :
    ∃ N : TreeN, ∀ i, PathLE N i → f i = f N := by
  obtain ⟨N, hN⟩ := hf 𝟙 zero_lt_one
  exact ⟨N, fun i hi => eq_of_globalR_lt_one (hN i N hi (TreeN.le_refl N))⟩

/-- Explicit-modulus version: the sequence is constant from `mu 𝟙` on. -/
theorem gcauchyMod_const {f : TreeN → Word (Child b)} {mu : QStar → TreeN} (hf : GCauchyMod f mu) :
    ∀ i, PathLE (mu 𝟙) i → f i = f (mu 𝟙) := fun i hi =>
  eq_of_globalR_lt_one (hf 𝟙 zero_lt_one i (mu 𝟙) hi (TreeN.le_refl _))

theorem eventuallyConst_converges {f : TreeN → Word (Child b)} {L : Word (Child b)}
    (h : EventuallyConst f L) : GConverges f L := fun _ heps =>
  match h with
  | ⟨N, hN⟩ => ⟨N, fun i hi => by rw [hN i hi, globalR_self]; exact heps⟩

theorem converges_eventuallyConst {f : TreeN → Word (Child b)} {L : Word (Child b)}
    (h : GConverges f L) : EventuallyConst f L :=
  match h 𝟙 zero_lt_one with
  | ⟨N, hN⟩ => ⟨N, fun i hi => eq_of_globalR_lt_one (hN i hi)⟩

/-- Convergence is exactly eventual constancy. -/
theorem gconverges_iff_eventually_const (f : TreeN → Word (Child b)) (L : Word (Child b)) :
    GConverges f L ↔ EventuallyConst f L :=
  ⟨converges_eventuallyConst, eventuallyConst_converges⟩

theorem eventuallyConst_gcauchy {f : TreeN → Word (Child b)} {L : Word (Child b)}
    (h : EventuallyConst f L) : GCauchy f := fun _ heps =>
  match h with
  | ⟨N, hN⟩ => ⟨N, fun i j hi hj => by rw [hN i hi, hN j hj, globalR_self]; exact heps⟩

/-- **C1/C2. Cauchy classification**: a vertex sequence is `globalR`-Cauchy iff it is
eventually constant. -/
theorem gcauchy_iff_eventually_const (f : TreeN → Word (Child b)) :
    GCauchy f ↔ ∃ L, EventuallyConst f L :=
  ⟨fun hf => match gcauchy_eventually_const hf with
    | ⟨N, hN⟩ => ⟨f N, N, hN⟩,
   fun ⟨_, h⟩ => eventuallyConst_gcauchy h⟩

/-- **C3. Sequential Cauchy completeness** (proposition-level Cauchy condition). -/
theorem gcauchy_converges {f : TreeN → Word (Child b)} (hf : GCauchy f) : ∃ L, GConverges f L :=
  match gcauchy_eventually_const hf with
  | ⟨N, hN⟩ => ⟨f N, eventuallyConst_converges ⟨N, hN⟩⟩

/-- **C3, explicit modulus**: the limit is the explicit vertex `f (mu 𝟙)`. -/
theorem gcauchyMod_converges {f : TreeN → Word (Child b)} {mu : QStar → TreeN}
    (hf : GCauchyMod f mu) : GConverges f (f (mu 𝟙)) :=
  eventuallyConst_converges ⟨mu 𝟙, gcauchyMod_const hf⟩

/-- Uniqueness of limits. -/
theorem gconverges_unique {f : TreeN → Word (Child b)} {L L' : Word (Child b)}
    (h : GConverges f L) (h' : GConverges f L') : L = L' := by
  obtain ⟨N, hN⟩ := converges_eventuallyConst h
  obtain ⟨N', hN'⟩ := converges_eventuallyConst h'
  have h1 : PathLE N (N + N') := TreeN.le_add N N'
  have h2 : PathLE N' (N + N') := by
    rw [TreeN.add_comm N N']
    exact TreeN.le_add N' N
  exact (hN _ h1).symm.trans (hN' _ h2)

/-- **C5 (sequence form of the completion).** Every Cauchy sequence is equivalent to the constant
sequence at its limit. -/
theorem gcauchy_equiv_const {f : TreeN → Word (Child b)} (hf : GCauchy f) :
    ∃ L, GEquiv f (fun _ => L) :=
  match gcauchy_eventually_const hf with
  | ⟨N, hN⟩ => ⟨f N, fun _ heps => ⟨N, fun i hi => by rw [hN i hi, globalR_self]; exact heps⟩⟩

/-- Two constant sequences are equivalent iff their values coincide: the vertex embedding into
Cauchy sequences modulo `GEquiv` is injective, and by `gcauchy_equiv_const` surjective. -/
theorem const_equiv_iff (p q : Word (Child b)) : GEquiv (fun _ => p) (fun _ => q) ↔ p = q :=
  ⟨fun h => match h 𝟙 zero_lt_one with
    | ⟨N, hN⟩ => eq_of_globalR_lt_one (hN N (TreeN.le_refl N)),
   fun e _ heps => ⟨TreeN.zero, fun _ _ => by
     show globalR p q < _
     rw [e, globalR_self]
     exact heps⟩⟩

/-! ## Infinite rays -/

/-- Consecutive prefixes of a ray are at global resistance `1`. -/
theorem globalR_prefix_succ (r : Ray (Child b)) (n : TreeN) :
    globalR (Ray.prefixAt r n) (Ray.prefixAt r (TreeN.succ n)) = 𝟙 := by
  rw [Ray.prefixAt_succ]
  exact globalR_parent_child _ _

/-- **C4. Growing ray prefixes are not Cauchy** in the ordinary resistance metric. -/
theorem prefix_not_gcauchy (r : Ray (Child b)) : ¬ GCauchy (Ray.prefixAt r) := by
  intro hf
  obtain ⟨N, hN⟩ := gcauchy_eventually_const hf
  have e := hN (TreeN.succ N) (TreeN.le_of_lt (TreeN.lt_succ_self N))
  rw [Ray.prefixAt_succ] at e
  exact word_ne_child _ _ e.symm

/-- The prefixes of a ray converge to no vertex. -/
theorem prefix_not_converges (r : Ray (Child b)) (L : Word (Child b)) :
    ¬ GConverges (Ray.prefixAt r) L := fun h =>
  prefix_not_gcauchy r (match converges_eventuallyConst h with
    | ⟨N, hN⟩ => eventuallyConst_gcauchy ⟨N, hN⟩)

end FTree

end LocalStar
end
