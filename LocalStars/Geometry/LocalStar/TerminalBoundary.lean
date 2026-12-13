module

public import LocalStar.TreeDirichlet

@[expose] public section

/-!
# Task 17 — Part VII (items 25–26). Necessity of a nonempty terminal set

Domain: the existing broad boundary interface of `TreeDirichlet` — a finite addressed subtree
`T : FTree b` (unit conductances, `QStar` scalars) and an **arbitrary** Boolean terminal predicate
`B : Word (Child b) → Bool`, including the empty one.  The restricted carrier `Ground.Terminals`
(nonempty by definition) is **not** changed.

* `HarmUnique T B` — uniqueness on `V(T)` of harmonic extensions, for all terminal data.
* **Necessary and sufficient** (`harm_unique_iff`): `HarmUnique T B ↔ BNonempty T B`.  Sufficiency is
  Task 03 `harm_unique`; necessity: if no vertex of `T` is a terminal, every constant potential is
  harmonic (`harm_const_of_noTerminal`), and the constants `0` and `1` differ at the anchor.
* Existence does **not** fail on the empty boundary — constants are harmonic extensions of any
  data (`harm_empty_exists`); what fails is uniqueness.
* The interior block on the empty boundary is the whole Laplacian `L_T`; it annihilates the
  constants (`actT_const`) and hence has **no left inverse** of any kind
  (`lap_no_left_inverse`).  A total-inverse convention (`inv 0 = 0`) does not create one.
* The meaningful response on the empty terminal carrier `B ∩ V = ∅` is the empty matrix; no
  theorem is stated about the values of the total definition `dtnMat T B` when `B ∩ V = ∅`
  (those values are not covered by any Task 03 law).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace FTree

variable {b : TreeN}

/-- The empty terminal predicate. -/
def emptyB : Word (Child b) → Bool := fun _ => false

/-- Uniqueness of harmonic extensions on the vertices of `T`, for every terminal datum. -/
def HarmUnique (T : FTree b) (B : Word (Child b) → Bool) : Prop :=
  ∀ f U U' : Word (Child b) → QStar, IsHarm T B f U → IsHarm T B f U' →
    ∀ x, InL x T.verts → U x = U' x

theorem not_bnonempty_empty (T : FTree b) : ¬ BNonempty T emptyB := fun ⟨_, _, h⟩ => nomatch h

/-- Either some vertex is a terminal, or none is (constructive, by recursion on the list). -/
theorem terminal_dichotomy (B : Word (Child b) → Bool) : ∀ l : List (Word (Child b)),
    (∃ x, InL x l ∧ B x = true) ∨ ∀ x, InL x l → B x = false
  | [] => Or.inr fun _ h => h.elim
  | a :: l => by
    cases hB : B a with
    | true => exact Or.inl ⟨a, Or.inl rfl, hB⟩
    | false =>
      rcases terminal_dichotomy B l with ⟨x, hx, hb⟩ | h
      · exact Or.inl ⟨x, Or.inr hx, hb⟩
      · refine Or.inr fun x hx => ?_
        rcases hx with e | hx
        · rw [e]
          exact hB
        · exact h x hx

/-- Without terminal vertices every constant potential is harmonic, for any data. -/
theorem harm_const_of_noTerminal (T : FTree b) {B : Word (Child b) → Bool}
    (h : ∀ x, InL x T.verts → B x = false) (f : Word (Child b) → QStar) (t : QStar) :
    IsHarm T B f (fun _ => t) :=
  ⟨fun x hx hb => absurd hb (by rw [h x hx]; exact fun e => (nomatch e)), fun x _ _ => actT_const T t x⟩

/-- On the empty boundary harmonic extensions exist (the constants). -/
theorem harm_empty_exists (T : FTree b) (f : Word (Child b) → QStar) :
    ∃ U, IsHarm T emptyB f U :=
  ⟨fun _ => 𝟘, harm_const_of_noTerminal T (fun _ _ => rfl) f 𝟘⟩

/-- On the empty boundary harmonic extensions are not unique. -/
theorem harm_empty_not_unique (T : FTree b) : ¬ HarmUnique T emptyB := fun h =>
  TField.zero_ne_one (h (fun _ => 𝟘) (fun _ => 𝟘) (fun _ => 𝟙)
    (harm_const_of_noTerminal T (fun _ _ => rfl) _ 𝟘)
    (harm_const_of_noTerminal T (fun _ _ => rfl) _ 𝟙) T.anchor T.anchor_mem)

/-- **Nonempty terminal set ⇔ uniqueness of harmonic extension.** -/
theorem harm_unique_iff (T : FTree b) (B : Word (Child b) → Bool) :
    HarmUnique T B ↔ BNonempty T B := by
  constructor
  · intro h
    rcases terminal_dichotomy B T.verts with hB | hB
    · exact hB
    · exact (TField.zero_ne_one (h (fun _ => 𝟘) (fun _ => 𝟘) (fun _ => 𝟙)
        (harm_const_of_noTerminal T hB _ 𝟘) (harm_const_of_noTerminal T hB _ 𝟙)
        T.anchor T.anchor_mem)).elim
  · intro hB f U U' hU hU'
    exact harm_unique T hB hU hU'

/-- **The full Laplacian (the interior block for the empty boundary) has no left inverse.** -/
theorem lap_no_left_inverse (T : FTree b) :
    ¬ ∃ G : (Word (Child b) → QStar) → (Word (Child b) → QStar),
      ∀ U x, InL x T.verts → G (actT T U) x = U x := by
  intro ⟨G, hG⟩
  have e : actT T (fun _ => (𝟘 : QStar)) = actT T (fun _ => (𝟙 : QStar)) :=
    funext fun x => (actT_const T 𝟘 x).trans (actT_const T 𝟙 x).symm
  have h0 := hG (fun _ => 𝟘) T.anchor T.anchor_mem
  have h1 := hG (fun _ => 𝟙) T.anchor T.anchor_mem
  rw [e] at h0
  exact TField.zero_ne_one (h0.symm.trans h1)

end FTree
end LocalStar
end
