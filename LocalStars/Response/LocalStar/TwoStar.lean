module

public import LocalStar.Embedding

@[expose] public section

/-!
# D12. Two adjacent outward stars: the actual union of addressed vertices and edges

Fix a center `v : Word (Child b)` and a child symbol `c : Child b` (its existence is the witness
that `b ≥ 1`); the adjacent center is `w = c :: v`.  The union of the two outward stars has the
ambient vertices

* `v`                      — addressed by `UV.left`,
* `d :: v` for every `d`   — addressed by `UV.mid d` (the shared vertex `w` is `UV.mid c`),
* `d :: c :: v` for every `d` — addressed by `UV.right d`,

and the ambient edges `Word.edgeTo v d` (`UE.l d`) and `Word.edgeTo (c :: v) d` (`UE.r d`).

`uembed v c` is the embedding of these addresses into ambient words.  It is injective
(`uembed_injective`) and its image is **exactly** the set-theoretic union of the two stars
(`inUnion_iff`); the two local stars sit inside it through `incL` and `incR c`, which commute with
the ambient star embeddings (`uembed_incL`, `uembed_incR`), and the two images meet exactly in the
shared vertex `UV.mid c` (`incL_eq_incR_iff`).  The edge addresses map injectively onto exactly
the union of the two ambient edge sets (`uedge_injective`, `inUnionEdges_iff`); the explicit edge
list is the concatenation of the two star edge lists and has no repetitions
(`unionEdges_nodup`).  Nothing is a manufactured disjoint union: every address *is* an ambient
word, and the overlap is exactly `w`.
-/

open ListOps

namespace LocalStar

/-- Addresses of the vertices of the union of the stars at `v` and `c :: v`. -/
inductive UV (b : TreeN) : Type
  | left : UV b
  | mid : Child b → UV b
  | right : Child b → UV b

/-- Addresses of the edges of the union: `l d` is `v → d :: v`, `r d` is `c :: v → d :: c :: v`. -/
inductive UE (b : TreeN) : Type
  | l : Child b → UE b
  | r : Child b → UE b

variable {b : TreeN}

namespace UV

/-- Decidable equality of union addresses. -/
def decEq : (x y : UV b) → Decidable (x = y)
  | left, left => isTrue rfl
  | left, mid _ => isFalse (fun h => nomatch h)
  | left, right _ => isFalse (fun h => nomatch h)
  | mid _, left => isFalse (fun h => nomatch h)
  | mid i, mid j =>
    match Child.decEq i j with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => h (by injection e))
  | mid _, right _ => isFalse (fun h => nomatch h)
  | right _, left => isFalse (fun h => nomatch h)
  | right _, mid _ => isFalse (fun h => nomatch h)
  | right i, right j =>
    match Child.decEq i j with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => h (by injection e))

instance : DecidableEq (UV b) := decEq

end UV

/-! ## Embedding of the union into the ambient word tree -/

/-- The ambient word addressed by a union vertex. -/
def uembed (v : Word (Child b)) (c : Child b) : UV b → Word (Child b)
  | UV.left => v
  | UV.mid d => d :: v
  | UV.right d => d :: c :: v

/-- The shared vertex `w = c :: v`. -/
def shared (c : Child b) : UV b := UV.mid c

theorem uembed_shared (v : Word (Child b)) (c : Child b) : uembed v c (shared c) = c :: v := rfl

/-- The union embedding is injective: distinct addresses are distinct ambient words. -/
theorem uembed_injective (v : Word (Child b)) (c : Child b) {x y : UV b}
    (h : uembed v c x = uembed v c y) : x = y := by
  cases x with
  | left =>
    cases y with
    | left => rfl
    | mid e => exact absurd h (word_ne_child v e)
    | right e => exact absurd h (word_ne_grandchild v e c)
  | mid d =>
    cases y with
    | left => exact absurd h.symm (word_ne_child v d)
    | mid e =>
      have h' : d :: v = e :: v := h
      injection h' with h1 _
      rw [h1]
    | right e =>
      have h' : d :: v = e :: c :: v := h
      injection h' with _ h2
      exact absurd h2 (word_ne_child v c)
  | right d =>
    cases y with
    | left => exact absurd h.symm (word_ne_grandchild v d c)
    | mid e =>
      have h' : d :: c :: v = e :: v := h
      injection h' with _ h2
      exact absurd h2.symm (word_ne_child v c)
    | right e =>
      have h' : d :: c :: v = e :: c :: v := h
      injection h' with h1 _
      rw [h1]

/-- Inclusion of the local vertices of the star at `v`. -/
def incL : LV b → UV b
  | LV.center => UV.left
  | LV.leaf d => UV.mid d

/-- Inclusion of the local vertices of the star at `c :: v`. -/
def incR (c : Child b) : LV b → UV b
  | LV.center => UV.mid c
  | LV.leaf d => UV.right d

theorem uembed_incL (v : Word (Child b)) (c : Child b) (x : LV b) :
    uembed v c (incL x) = embed v x := by
  cases x <;> rfl

theorem uembed_incR (v : Word (Child b)) (c : Child b) (x : LV b) :
    uembed v c (incR c x) = embed (c :: v) x := by
  cases x <;> rfl

/-- **The two local stars meet exactly at the shared vertex**: `incL x = incR c y` iff `x` is
the leaf `c` of the first star and `y` is the center of the second. -/
theorem incL_eq_incR_iff (c : Child b) (x y : LV b) :
    incL x = incR c y ↔ (x = LV.leaf c ∧ y = LV.center) := by
  constructor
  · intro h
    cases x with
    | center => cases y with
      | center => exact (nomatch h)
      | leaf _ => exact (nomatch h)
    | leaf d => cases y with
      | center =>
        have h' : UV.mid d = UV.mid c := h
        injection h' with h1
        rw [h1]
        exact ⟨rfl, rfl⟩
      | leaf _ => exact (nomatch h)
  · intro ⟨h1, h2⟩
    rw [h1, h2]
    rfl

/-- Every union vertex lies in (at least) one of the two local stars. -/
theorem union_cover (c : Child b) (z : UV b) : (∃ x, incL x = z) ∨ (∃ y, incR c y = z) := by
  cases z with
  | left => exact Or.inl ⟨LV.center, rfl⟩
  | mid d => exact Or.inl ⟨LV.leaf d, rfl⟩
  | right d => exact Or.inr ⟨LV.leaf d, rfl⟩

/-- **The image of the union embedding is exactly the union of the two ambient stars.** -/
theorem inUnion_iff (v : Word (Child b)) (c : Child b) (u : Word (Child b)) :
    (InStar v u ∨ InStar (c :: v) u) ↔ ∃ z : UV b, uembed v c z = u := by
  constructor
  · intro h
    cases h with
    | inl h1 =>
      obtain ⟨x, hx⟩ := (inStar_iff_embed v u).mp h1
      exact ⟨incL x, by rw [uembed_incL]; exact hx⟩
    | inr h2 =>
      obtain ⟨x, hx⟩ := (inStar_iff_embed (c :: v) u).mp h2
      exact ⟨incR c x, by rw [uembed_incR]; exact hx⟩
  · intro ⟨z, hz⟩
    cases union_cover c z with
    | inl hl =>
      obtain ⟨x, hx⟩ := hl
      rw [← hx, uembed_incL] at hz
      exact Or.inl ((inStar_iff_embed v u).mpr ⟨x, hz⟩)
    | inr hr =>
      obtain ⟨x, hx⟩ := hr
      rw [← hx, uembed_incR] at hz
      exact Or.inr ((inStar_iff_embed (c :: v) u).mpr ⟨x, hz⟩)

/-- The overlap of the two ambient stars, read on union addresses, is exactly `shared c`. -/
theorem union_overlap (v : Word (Child b)) (c : Child b) (z : UV b) :
    (InStar v (uembed v c z) ∧ InStar (c :: v) (uembed v c z)) ↔ z = shared c := by
  rw [adjacent_overlap]
  exact ⟨fun h => uembed_injective v c h, fun h => by rw [h]; rfl⟩

/-! ## Edges of the union -/

/-- Tail (parent end) of a union edge. -/
def UE.tail (c : Child b) : UE b → UV b
  | UE.l _ => UV.left
  | UE.r _ => UV.mid c

/-- Head (child end) of a union edge. -/
def UE.head : UE b → UV b
  | UE.l d => UV.mid d
  | UE.r d => UV.right d

/-- Whether a union edge belongs to the first star. -/
def UE.isLeft : UE b → Bool
  | UE.l _ => true
  | UE.r _ => false

/-- The ambient primitive edge addressed by a union edge. -/
def uedge (v : Word (Child b)) (c : Child b) : UE b → Word.Edge (Child b)
  | UE.l d => Word.edgeTo v d
  | UE.r d => Word.edgeTo (c :: v) d

/-- Correct incidence: the ambient edge runs from the embedded tail to the embedded head. -/
theorem uedge_incidence (v : Word (Child b)) (c : Child b) (e : UE b) :
    (uedge v c e).parent = uembed v c (UE.tail c e) ∧
      (uedge v c e).child = uembed v c (UE.head e) := by
  cases e <;> exact ⟨rfl, rfl⟩

/-- Left edges are exactly the star edges of `v`, right edges those of `c :: v`. -/
theorem uedge_star (v : Word (Child b)) (c : Child b) (e : UE b) :
    (e.isLeft = true → StarEdge v (uedge v c e)) ∧
      (e.isLeft = false → StarEdge (c :: v) (uedge v c e)) := by
  cases e with
  | l d => exact ⟨fun _ => rfl, fun h => (nomatch h)⟩
  | r d => exact ⟨fun h => (nomatch h), fun _ => rfl⟩

/-- Distinct edge addresses give distinct ambient edges (no double counting). -/
theorem uedge_injective (v : Word (Child b)) (c : Child b) {e f : UE b}
    (h : uedge v c e = uedge v c f) : e = f := by
  cases e with
  | l d =>
    cases f with
    | l d' => rw [edgeTo_injective v h]
    | r d' =>
      have h1 := congrArg Word.Edge.parent h
      exact absurd h1 (word_ne_child v c)
  | r d =>
    cases f with
    | l d' =>
      have h1 := congrArg Word.Edge.parent h
      exact absurd h1.symm (word_ne_child v c)
    | r d' => rw [edgeTo_injective (c :: v) h]

/-- **The union edges are exactly the edges of the two stars.** -/
theorem inUnionEdges_iff (v : Word (Child b)) (c : Child b) (e : Word.Edge (Child b)) :
    (StarEdge v e ∨ StarEdge (c :: v) e) ↔ ∃ f : UE b, uedge v c f = e := by
  constructor
  · intro h
    cases h with
    | inl h1 =>
      obtain ⟨d, hd⟩ := (starEdge_iff v e).mp h1
      exact ⟨UE.l d, hd.symm⟩
    | inr h2 =>
      obtain ⟨d, hd⟩ := (starEdge_iff (c :: v) e).mp h2
      exact ⟨UE.r d, hd.symm⟩
  · intro ⟨f, hf⟩
    rw [← hf]
    cases f with
    | l d => exact Or.inl rfl
    | r d => exact Or.inr rfl

/-- The explicit edge list of the union: the concatenation of the two star edge lists. -/
def unionEdges (v : Word (Child b)) (c : Child b) : List (Word.Edge (Child b)) :=
  appL (starEdges v) (starEdges (c :: v))

theorem inL_appL_split {α : Type} {a : α} : (l m : List α) → InL a (appL l m) → InL a l ∨ InL a m
  | [], _, h => Or.inr h
  | _ :: l, m, h => match h with
    | Or.inl e => Or.inl (Or.inl e)
    | Or.inr h' => match inL_appL_split l m h' with
      | Or.inl h1 => Or.inl (Or.inr h1)
      | Or.inr h2 => Or.inr h2

theorem nodup_appL_disj {α : Type} : (l m : List α) → NodupL l → NodupL m →
    (∀ x, InL x l → InL x m → False) → NodupL (appL l m)
  | [], _, _, hm, _ => hm
  | x :: l, m, hl, hm, hd => by
    refine ⟨fun hx => ?_, nodup_appL_disj l m hl.2 hm (fun y hy hy' => hd y (Or.inr hy) hy')⟩
    cases inL_appL_split l m hx with
    | inl h => exact hl.1 h
    | inr h => exact hd x (Or.inl rfl) h

/-- **The union edge list has no repetitions**: the two edge sets are disjoint. -/
theorem unionEdges_nodup (v : Word (Child b)) (c : Child b) : NodupL (unionEdges v c) :=
  nodup_appL_disj _ _ (nodup_starEdges v) (nodup_starEdges (c :: v)) (fun e h1 h2 =>
    adjacent_edges_disjoint v c e
      ⟨(mem_starEdges_iff v e).mp h1, (mem_starEdges_iff (c :: v) e).mp h2⟩)

theorem mem_unionEdges_iff (v : Word (Child b)) (c : Child b) (e : Word.Edge (Child b)) :
    InL e (unionEdges v c) ↔ (StarEdge v e ∨ StarEdge (c :: v) e) := by
  rw [← mem_starEdges_iff v e, ← mem_starEdges_iff (c :: v) e]
  exact ⟨fun h => inL_appL_split _ _ h, fun h => match h with
    | Or.inl h1 => inL_appL_left _ h1
    | Or.inr h2 => inL_appL_right _ h2⟩

/-- The enumeration of the union edge addresses (first-star edges, then second-star edges). -/
def ueEnum (b : TreeN) : List (UE b) := appL (mapL UE.l (Child.enum b)) (mapL UE.r (Child.enum b))

theorem mapL_comp {α β γ : Type} (f : β → γ) (g : α → β) : (l : List α) →
    mapL f (mapL g l) = mapL (fun x => f (g x)) l
  | [] => rfl
  | x :: l => congrArg (List.cons (f (g x))) (mapL_comp f g l)

/-- **The edge addresses enumerate exactly the explicit ambient union edge list.** -/
theorem mapL_uedge_ueEnum (v : Word (Child b)) (c : Child b) :
    mapL (uedge v c) (ueEnum b) = unionEdges v c := by
  unfold ueEnum unionEdges starEdges
  rw [mapL_appL, mapL_comp, mapL_comp]
  rfl

end LocalStar
end
