module

public import PrimitiveTree.FiniteWords

@[expose] public section

/-!
# A1. Addressed outward stars embedded in the ambient word tree

For an arity `b : TreeN`, a center `v : Word (Child b)` and a child symbol `c : Child b`, the
child vertex is `c :: v`.  The **outward star** at `v` consists of `v`, all `c :: v`, and exactly
the primitive edges `Word.edgeTo v c`.  The incoming edge of a nonroot center is not part of it.

* `LV b` — the finite addressed local vertices: one `center` and one `leaf c` per child symbol;
* `embed v` — their embedding into ambient words (`center ↦ v`, `leaf c ↦ c :: v`);
* `InStar v u`, `StarEdge v e`, `starEdges v` — the star's vertices and edges in the ambient tree.

Everything holds for every center, the root `[]` included, and for every arity (for arity one
the star has exactly one leaf; no second child is assumed).
-/

open ListOps

namespace LocalStar

/-- The addressed local vertices of an outward star of arity `b`. -/
inductive LV (b : TreeN) : Type
  | center : LV b
  | leaf : Child b → LV b

namespace LV

/-- Decidable equality of local vertices. -/
def decEq {b : TreeN} : (x y : LV b) → Decidable (x = y)
  | center, center => isTrue rfl
  | center, leaf _ => isFalse (fun h => nomatch h)
  | leaf _, center => isFalse (fun h => nomatch h)
  | leaf i, leaf j =>
    match Child.decEq i j with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => h (by injection e))

instance {b : TreeN} : DecidableEq (LV b) := decEq

theorem leaf_injective {b : TreeN} {i j : Child b} (h : leaf i = leaf j) : i = j := by
  injection h

theorem center_ne_leaf {b : TreeN} (i : Child b) : (center : LV b) ≠ leaf i :=
  fun h => nomatch h

end LV

variable {b : TreeN}

/-- The embedding of the local vertices of the star at `v` into ambient words. -/
def embed (v : Word (Child b)) : LV b → Word (Child b)
  | LV.center => v
  | LV.leaf c => c :: v

theorem embed_center (v : Word (Child b)) : embed v LV.center = v := rfl

theorem embed_leaf (v : Word (Child b)) (c : Child b) : embed v (LV.leaf c) = c :: v := rfl

/-- A word is never equal to one of its children. -/
theorem word_ne_child (v : Word (Child b)) (c : Child b) : v ≠ c :: v :=
  fun h => appL_cons_ne [] c v h.symm

/-- A word is never equal to one of its grandchildren. -/
theorem word_ne_grandchild (v : Word (Child b)) (d c : Child b) : v ≠ d :: c :: v :=
  fun h => appL_cons_ne [d] c v h.symm

/-- Center/child separation. -/
theorem embed_center_ne_leaf (v : Word (Child b)) (c : Child b) :
    embed v LV.center ≠ embed v (LV.leaf c) := word_ne_child v c

/-- Child injectivity. -/
theorem embed_leaf_injective (v : Word (Child b)) {c d : Child b}
    (h : embed v (LV.leaf c) = embed v (LV.leaf d)) : c = d := Word.child_injective h

/-- **The embedding is injective.** -/
theorem embed_injective (v : Word (Child b)) {x y : LV b} (h : embed v x = embed v y) : x = y := by
  cases x with
  | center =>
    cases y with
    | center => rfl
    | leaf d => exact absurd h (embed_center_ne_leaf v d)
  | leaf c =>
    cases y with
    | center => exact absurd h.symm (embed_center_ne_leaf v c)
    | leaf d => rw [embed_leaf_injective v h]

/-! ## Vertices and edges of the star in the ambient tree -/

/-- Ambient vertices of the outward star at `v`: the center and its children. -/
def InStar (v u : Word (Child b)) : Prop := u = v ∨ Word.IsParent v u

/-- The image of the embedding is exactly the star's vertex set. -/
theorem inStar_iff_embed (v u : Word (Child b)) : InStar v u ↔ ∃ x : LV b, embed v x = u := by
  constructor
  · intro h
    cases h with
    | inl e => exact ⟨LV.center, e.symm⟩
    | inr hp =>
      obtain ⟨c, hc⟩ := hp
      exact ⟨LV.leaf c, hc.symm⟩
  · intro ⟨x, hx⟩
    cases x with
    | center => exact Or.inl hx.symm
    | leaf c => exact Or.inr ⟨c, hx.symm⟩

theorem inStar_embed (v : Word (Child b)) (x : LV b) : InStar v (embed v x) :=
  (inStar_iff_embed v _).mpr ⟨x, rfl⟩

/-- An ambient edge belongs to the outward star at `v` iff its parent endpoint is `v`. -/
def StarEdge (v : Word (Child b)) (e : Word.Edge (Child b)) : Prop := e.parent = v

/-- Every edge is the primitive edge from its parent along its symbol. -/
theorem edge_eq_edgeTo (e : Word.Edge (Child b)) : e = Word.edgeTo e.parent e.sym :=
  Word.Edge.ext rfl rfl

/-- The star edges are exactly the primitive edges `Word.edgeTo v c`. -/
theorem starEdge_iff (v : Word (Child b)) (e : Word.Edge (Child b)) :
    StarEdge v e ↔ ∃ c, e = Word.edgeTo v c := by
  constructor
  · intro h
    refine ⟨e.sym, ?_⟩
    have h2 := edge_eq_edgeTo e
    rw [h] at h2
    exact h2
  · intro ⟨c, hc⟩
    rw [hc]
    rfl

/-- Correct incidence: the star edge along `c` joins the embedded center and leaf `c`. -/
theorem starEdge_incidence (v : Word (Child b)) (c : Child b) :
    (Word.edgeTo v c).parent = embed v LV.center ∧ (Word.edgeTo v c).child = embed v (LV.leaf c) ∧
      StarEdge v (Word.edgeTo v c) := ⟨rfl, rfl, rfl⟩

/-- Both endpoints of a star edge are star vertices. -/
theorem starEdge_endpoints {v : Word (Child b)} {e : Word.Edge (Child b)} (h : StarEdge v e) :
    InStar v e.parent ∧ InStar v e.child :=
  ⟨Or.inl h, Or.inr ⟨e.sym, by rw [e.incid, h]⟩⟩

/-- **The star is an induced subgraph**: an ambient edge whose two endpoints are star vertices
is a star edge. -/
theorem starEdge_of_endpoints {v : Word (Child b)} {e : Word.Edge (Child b)}
    (hp : InStar v e.parent) (hc : InStar v e.child) : StarEdge v e := by
  cases hp with
  | inl h => exact h
  | inr h =>
    obtain ⟨d, hd⟩ := h
    exfalso
    have hch := e.incid
    rw [hd] at hch
    cases hc with
    | inl h2 =>
      rw [hch] at h2
      exact word_ne_grandchild v e.sym d h2.symm
    | inr h2 =>
      obtain ⟨d', hd'⟩ := h2
      rw [hch] at hd'
      injection hd' with _ h3
      exact word_ne_child v d h3.symm

/-- The incoming edge of a nonroot center is not a star edge. -/
theorem incoming_not_starEdge (p : Word (Child b)) (d : Child b) :
    ¬ StarEdge (d :: p) (Word.edgeTo p d) := fun h => word_ne_child p d h

/-- The explicit list of star edges, in the order of the child enumeration. -/
def starEdges (v : Word (Child b)) : List (Word.Edge (Child b)) :=
  mapL (Word.edgeTo v) (Child.enum b)

theorem mem_starEdges_iff (v : Word (Child b)) (e : Word.Edge (Child b)) :
    InL e (starEdges v) ↔ StarEdge v e := by
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := inL_mapL_inv h
    exact (starEdge_iff v e).mpr ⟨c, hc⟩
  · intro h
    obtain ⟨c, hc⟩ := (starEdge_iff v e).mp h
    rw [hc]
    exact inL_mapL _ (Child.mem_enum b c)

theorem edgeTo_injective (v : Word (Child b)) {c d : Child b}
    (h : Word.edgeTo v c = Word.edgeTo v d) : c = d := congrArg Word.Edge.sym h

theorem nodup_mapL_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    (l : List α) → NodupL l → NodupL (mapL f l)
  | [], _ => trivial
  | x :: l, h => by
    refine ⟨fun hx => ?_, nodup_mapL_inj f hf l h.2⟩
    obtain ⟨y, hy, e⟩ := inL_mapL_inv hx
    rw [hf x y e] at h
    exact h.1 hy

/-- The star edge list has no repetitions. -/
theorem nodup_starEdges (v : Word (Child b)) : NodupL (starEdges v) :=
  nodup_mapL_inj _ (fun _ _ h => edgeTo_injective v h) _ (Child.nodup_enum b)

/-! ## Adjacent centers -/

/-- **Overlap of adjacent stars**: for `w = c :: v`, `V_v ∩ V_w = {w}`. -/
theorem adjacent_overlap (v : Word (Child b)) (c : Child b) (u : Word (Child b)) :
    (InStar v u ∧ InStar (c :: v) u) ↔ u = c :: v := by
  constructor
  · intro ⟨h1, h2⟩
    cases h2 with
    | inl e => exact e
    | inr hp =>
      obtain ⟨d, hd⟩ := hp
      exfalso
      cases h1 with
      | inl e =>
        rw [hd] at e
        exact word_ne_grandchild v d c e.symm
      | inr hq =>
        obtain ⟨d', hd'⟩ := hq
        rw [hd] at hd'
        injection hd' with _ h3
        exact word_ne_child v c h3.symm
  · intro h
    rw [h]
    exact ⟨Or.inr ⟨c, rfl⟩, Or.inl rfl⟩

/-- **Disjoint edge sets** of adjacent stars. -/
theorem adjacent_edges_disjoint (v : Word (Child b)) (c : Child b) (e : Word.Edge (Child b)) :
    ¬ (StarEdge v e ∧ StarEdge (c :: v) e) := fun ⟨h1, h2⟩ => by
  have h3 : e.parent = c :: v := h2
  rw [h1] at h3
  exact word_ne_child v c h3

/-- **Unique ownership**: every ambient parent-to-child edge belongs to the outward star centered
at its parent, and to no other outward star. -/
theorem unique_owner (e : Word.Edge (Child b)) :
    StarEdge e.parent e ∧ ∀ x, StarEdge x e → x = e.parent :=
  ⟨rfl, fun _ h => h.symm⟩

/-! ## Arity one and the root -/

/-- For arity one the star has exactly two local vertices; no second child exists. -/
theorem arity_one_vertices (x : LV TreeN.one) :
    x = LV.center ∨ x = LV.leaf (Child.first (TreeN.zero_lt_succ TreeN.zero)) := by
  cases x with
  | center => exact Or.inl rfl
  | leaf c => exact Or.inr (by rw [Child.one_unique c]; rfl)

/-- The star at the root: the root and the one-letter words. -/
theorem inStar_root (u : Word (Child b)) : InStar Word.root u ↔ u = [] ∨ ∃ c, u = [c] :=
  ⟨fun h => match h with
    | Or.inl e => Or.inl e
    | Or.inr ⟨c, hc⟩ => Or.inr ⟨c, hc⟩,
   fun h => match h with
    | Or.inl e => Or.inl e
    | Or.inr ⟨c, hc⟩ => Or.inr ⟨c, hc⟩⟩

end LocalStar
end
