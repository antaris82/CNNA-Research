module

public import Foundation.ListSums
public import LocalStar.Embedding

@[expose] public section

/-!
# Task 03 — A. Finite addressed subtrees of the `b`-ary word tree

* `sumL l f` — the finite sum of `f` over an enumerated list `l` (structural recursion; it is
  the Foundation sum `sumList (mapL f l)`, `sumL_eq_sumList`), with linearity, nonnegativity,
  double-sum exchange, Kronecker sifting (`sumL_pt`) and **enumeration invariance**
  (`sumL_sub_carrier`, `sumL_perm`): a sum over a duplicate-free list depends only on the set of
  listed elements.
* `FTree b` — a finite, nonempty, connected primitive-edge subtree of `Word (Child b)`: a
  duplicate-free list of ambient words with an anchor, every listed word a descendant of the
  anchor, closed under taking parents up to the anchor.  The anchor need not be the ambient root.
* `edges T` — the primitive edges of `T`, built from the ambient parent–child incidence: one
  edge `Word.edgeTo p c` for every listed `c :: p` whose parent `p` is listed.  `mem_edges_iff`:
  an ambient edge belongs to `T` iff both endpoints are listed.  `edges_nodup`, unique parent
  (`edge_unique_parent`), the anchor has no edge from its parent (`anchor_no_parent_edge`),
  connectedness to the anchor (`walk_to_anchor`), acyclicity (`tree_no_cycle`).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

/-! Generic finite sums and list helpers are provided by Foundation.ListSums. -/

/-! ## Finite addressed subtrees -/

/-- A **finite, nonempty, connected primitive-edge subtree** of the ambient word tree
`Word (Child b)`: a duplicate-free enumeration `verts` of ambient words, an `anchor` among them,
every listed word lying below the anchor, and every listed word other than the anchor having
its (ambient) parent listed.  Addresses are the ambient words themselves. -/
structure FTree (b : TreeN) where
  anchor : Word (Child b)
  verts : List (Word (Child b))
  nodup : NodupL verts
  anchor_mem : InL anchor verts
  desc : ∀ x, InL x verts → Word.IsDesc anchor x
  closed : ∀ (c : Child b) (p : Word (Child b)), InL (c :: p) verts → c :: p ≠ anchor →
    InL p verts

namespace FTree

variable {b : TreeN}

/-- Vertex membership. -/
def Mem (T : FTree b) (x : Word (Child b)) : Prop := InL x T.verts

/-- Boolean vertex membership. -/
def memV (T : FTree b) (x : Word (Child b)) : Bool := memB x T.verts

/-- The edges of `T` contributed by a listed word: the edge from its ambient parent, if that
parent is listed. -/
def parentEdge (V : List (Word (Child b))) : Word (Child b) → List (Word.Edge (Child b))
  | [] => []
  | c :: p =>
    match memB p V with
    | true => [Word.edgeTo p c]
    | false => []

/-- **The primitive edges of `T`**, inherited from the ambient parent–child incidence. -/
def edges (T : FTree b) : List (Word.Edge (Child b)) := bindL (parentEdge T.verts) T.verts

/-- Decidable equality of ambient edges (through parent and child symbol). -/
def edgeDecEq (e f : Word.Edge (Child b)) : Decidable (e = f) :=
  match decEq e.parent f.parent, Child.decEq e.sym f.sym with
  | isTrue h1, isTrue h2 => isTrue (Word.Edge.ext h1 h2)
  | isFalse h, _ => isFalse (fun h' => h (h' ▸ rfl))
  | _, isFalse h => isFalse (fun h' => h (h' ▸ rfl))

instance : DecidableEq (Word.Edge (Child b)) := edgeDecEq

/-- An ambient edge belongs to `T` when both endpoints are vertices of `T`. -/
def IsEdge (T : FTree b) (e : Word.Edge (Child b)) : Prop :=
  InL e.parent T.verts ∧ InL e.child T.verts

theorem mem_parentEdge {V : List (Word (Child b))} {z : Word (Child b)} {e : Word.Edge (Child b)}
    (h : InL e (parentEdge V z)) : e.child = z ∧ InL e.parent V := by
  cases z with
  | nil => exact h.elim
  | cons c p =>
    revert h
    show InL e (match memB p V with | true => [Word.edgeTo p c] | false => []) → _
    cases hm : memB p V with
    | false => exact fun h => h.elim
    | true =>
      intro h
      cases h with
      | inl he => rw [he]; exact ⟨rfl, (memB_iff p V).mp hm⟩
      | inr h => exact h.elim

theorem parentEdge_nodup (V : List (Word (Child b))) (z : Word (Child b)) :
    NodupL (parentEdge V z) := by
  cases z with
  | nil => exact trivial
  | cons c p =>
    show NodupL (match memB p V with | true => [Word.edgeTo p c] | false => [])
    cases memB p V with
    | false => exact trivial
    | true => exact ⟨fun h => h.elim, trivial⟩

/-- **Edge characterization**: an ambient edge is listed in `edges T` iff both of its endpoints
are vertices of `T`. -/
theorem mem_edges_iff (T : FTree b) (e : Word.Edge (Child b)) : InL e T.edges ↔ T.IsEdge e := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := (inL_bindL_iff _ _ e).mp h
    obtain ⟨h1, h2⟩ := mem_parentEdge he
    rw [← h1] at hz
    exact ⟨h2, hz⟩
  · intro ⟨hp, hc⟩
    refine (inL_bindL_iff _ _ e).mpr ⟨e.child, hc, ?_⟩
    have ee : e = Word.edgeTo e.parent e.sym := edge_eq_edgeTo e
    rw [e.incid]
    show InL e (match memB e.parent T.verts with | true => [Word.edgeTo e.parent e.sym] | false => [])
    rw [memB_true hp]
    exact Or.inl ee

theorem edge_parent_mem {T : FTree b} {e : Word.Edge (Child b)} (h : InL e T.edges) :
    InL e.parent T.verts := ((mem_edges_iff T e).mp h).1

theorem edge_child_mem {T : FTree b} {e : Word.Edge (Child b)} (h : InL e T.edges) :
    InL e.child T.verts := ((mem_edges_iff T e).mp h).2

/-- No edge is listed twice. -/
theorem edges_nodup (T : FTree b) : NodupL T.edges :=
  nodup_bindL _ T.nodup (parentEdge_nodup _) (fun _ _ _ h1 h2 =>
    (mem_parentEdge h1).1.symm.trans (mem_parentEdge h2).1)

/-- The endpoints of an edge are distinct. -/
theorem edge_child_ne_parent (e : Word.Edge (Child b)) : e.child ≠ e.parent := by
  rw [e.incid]
  exact fun h => word_ne_child e.parent e.sym h.symm

/-- Sums over the edges of `T` are sums over the listed words of their parent edges. -/
theorem sumL_edges (T : FTree b) (g : Word.Edge (Child b) → QStar) :
    sumL T.edges g = sumL T.verts (fun z => sumL (parentEdge T.verts z) g) :=
  sumL_bindL _ _ g

/-- A listed word below the anchor that is not the anchor is a child word whose parent lies
below the anchor. -/
theorem desc_step {a x : Word (Child b)} (h : Word.IsDesc a x) (hne : x ≠ a) :
    ∃ c p, x = c :: p ∧ Word.IsDesc a p := by
  obtain ⟨l, hl⟩ := h
  cases l with
  | nil => exact absurd hl hne
  | cons c l => exact ⟨c, appL l a, hl, l, rfl⟩

/-- **Unique parent / edge ownership**: every vertex other than the anchor is the child endpoint
of exactly one edge of `T`; that edge is owned by (has tail at) its parent. -/
theorem edge_unique_parent (T : FTree b) {x : Word (Child b)} (hx : InL x T.verts)
    (hne : x ≠ T.anchor) :
    (∃ e, InL e T.edges ∧ e.child = x) ∧
      ∀ e f, InL e T.edges → InL f T.edges → e.child = x → f.child = x → e = f := by
  refine ⟨?_, fun e f _ _ h1 h2 => Word.Edge.eq_of_child (h1.trans h2.symm)⟩
  obtain ⟨c, p, hxp, _⟩ := desc_step (T.desc x hx) hne
  rw [hxp] at hx hne
  exact ⟨Word.edgeTo p c, (mem_edges_iff T _).mpr ⟨T.closed c p hx hne, hx⟩, hxp.symm⟩

/-- The anchor has no incoming edge in `T` (its ambient parent, if any, is not listed). -/
theorem anchor_no_parent_edge (T : FTree b) (e : Word.Edge (Child b)) (h : InL e T.edges) :
    e.child ≠ T.anchor := by
  intro he
  obtain ⟨l, hl⟩ := T.desc e.parent (edge_parent_mem h)
  rw [← he, e.incid] at hl
  exact appL_cons_ne l e.sym e.parent hl.symm

/-- **Connectedness**: every vertex is joined to the anchor by a walk along edges of `T`. -/
theorem walk_to_anchor (T : FTree b) : ∀ x, InL x T.verts →
    ∃ es, Word.Walk x T.anchor es ∧ ∀ e, InL e es → InL e T.edges := by
  intro x
  induction x with
  | nil =>
    intro hx
    obtain ⟨l, hl⟩ := T.desc [] hx
    have ha : T.anchor = [] := appL_eq_nil hl.symm
    rw [ha]
    exact ⟨[], Word.Walk.nil _, fun _ h => h.elim⟩
  | cons c p ih =>
    intro hx
    match decEq (c :: p) T.anchor with
    | isTrue e =>
      rw [e]
      exact ⟨[], Word.Walk.nil _, fun _ h => h.elim⟩
    | isFalse ne =>
      have hp := T.closed c p hx ne
      obtain ⟨es, hw, hes⟩ := ih hp
      refine ⟨Word.edgeTo p c :: es, Word.Walk.down (Word.edgeTo p c) hw, fun e he => ?_⟩
      cases he with
      | inl e' => rw [e']; exact (mem_edges_iff T _).mpr ⟨hp, hx⟩
      | inr he => exact hes e he

/-- Any two vertices of `T` are joined by a walk along edges of `T`. -/
theorem connected (T : FTree b) {x y : Word (Child b)} (hx : InL x T.verts) (hy : InL y T.verts) :
    ∃ es, Word.Walk x y es ∧ ∀ e, InL e es → InL e T.edges := by
  obtain ⟨es, h1, h1e⟩ := walk_to_anchor T x hx
  obtain ⟨fs, h2, h2e⟩ := walk_to_anchor T y hy
  have rev : ∀ {u v : Word (Child b)} {gs : List (Word.Edge (Child b))}, Word.Walk u v gs →
      ∃ hs, Word.Walk v u hs ∧ ∀ e, InL e hs → InL e gs := by
    intro u v gs h
    induction h with
    | nil u => exact ⟨[], Word.Walk.nil u, fun _ h => h.elim⟩
    | up e _ ih =>
      obtain ⟨hs, hw, hsub⟩ := ih
      refine ⟨appL hs [e], Word.Walk.append hw (Word.Walk.down e (Word.Walk.nil _)), fun f hf => ?_⟩
      cases inL_appL_cases hs [e] hf with
      | inl h => exact Or.inr (hsub f h)
      | inr h => exact Or.inl (h.elim (fun x => x) (fun h => h.elim))
    | down e _ ih =>
      obtain ⟨hs, hw, hsub⟩ := ih
      refine ⟨appL hs [e], Word.Walk.append hw (Word.Walk.up e (Word.Walk.nil _)), fun f hf => ?_⟩
      cases inL_appL_cases hs [e] hf with
      | inl h => exact Or.inr (hsub f h)
      | inr h => exact Or.inl (h.elim (fun x => x) (fun h => h.elim))
  obtain ⟨gs, h3, h3e⟩ := rev h2
  refine ⟨appL es gs, Word.Walk.append h1 h3, fun e he => ?_⟩
  cases inL_appL_cases es gs he with
  | inl h => exact h1e e h
  | inr h => exact h2e e (h3e e h)

/-- **Acyclicity**: there is no closed walk of positive length along pairwise distinct edges of
`T` (inherited from the ambient tree). -/
theorem tree_no_cycle (T : FTree b) {u : Word (Child b)} {e : Word.Edge (Child b)}
    {es : List (Word.Edge (Child b))} (h : Word.Walk u u (e :: es)) (hnd : NodupL (e :: es))
    (_hT : ∀ f, InL f (e :: es) → InL f T.edges) : False :=
  Word.no_cycle h hnd

/-- The edge set depends only on the vertex set, not on the chosen enumeration. -/
theorem mem_edges_congr {T T' : FTree b} (h : ∀ x, InL x T.verts ↔ InL x T'.verts)
    (e : Word.Edge (Child b)) : InL e T.edges ↔ InL e T'.edges := by
  rw [mem_edges_iff, mem_edges_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(h _).mp h1, (h _).mp h2⟩, fun ⟨h1, h2⟩ => ⟨(h _).mpr h1, (h _).mpr h2⟩⟩

end FTree

end LocalStar
end
