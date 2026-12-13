module

public import LocalStar.InformationFibers
public import LocalStar.FreeTrace

@[expose] public section

/-!
# Task 15 — Part IX. Free terminal responses: what `T ↦ Λ(T,B)` retains

Carrier: the existing finite addressed subtrees `FTree b` of the fixed word tree, a fixed finite
nonempty terminal set `B : Terminals b`, and the existing free response
`respOf B T := dtnMat T B.memB : Word (Child b) → Word (Child b) → QStar`.

* **Positive classification of one family** (from `dtnMat_eq_freeResp`, Task 12): on the domain
  of subtrees containing `B` the response map is constant, equal to `freeResp B`
  (`respOf_eq_free`); hence any two such subtrees are in the same response fiber
  (`respOf_same_fiber`), and every observable factors on that domain only if it is constant there
  (`factorsOn_domain_iff`).
* **Information loss** (CASE G): for `B = {root}` and any child `c` (arity `b ≥ 1`), the hull of
  `{root}` and the hull of `{[c]}` are different primitive subnetworks (they differ on the vertex
  `[c]`) with identical free responses (`subnetwork_collision`); the vertex set is not
  reconstructible from the response (`vertices_not_from_response`).
* No claim is made that this family exhausts all response fibers: subtrees **not** containing `B`
  are outside the domain, and the response on them is not classified here.
-/

open CSR CRing TField TOField FinSum ListOps
open LocalStar.Ground (Terminals)

namespace LocalStar
namespace RespInfo

open Info FTree

variable {b : TreeN}

/-- The free response of a finite subtree on the fixed terminal set. -/
def respOf (B : Terminals b) (T : FTree b) : Word (Child b) → Word (Child b) → QStar :=
  dtnMat T B.memB

/-- The admissible domain: subtrees containing every terminal. -/
def Contains (B : Terminals b) (T : FTree b) : Prop := ∀ x, InL x B.list → InL x T.verts

theorem respOf_eq_free (B : Terminals b) {T : FTree b} (h : Contains B T) : respOf B T = freeResp B :=
  funext fun x => funext fun y => dtnMat_eq_freeResp B h x y

/-- All admissible subtrees lie in one response fiber. -/
theorem respOf_same_fiber (B : Terminals b) {T T' : FTree b} (h : Contains B T) (h' : Contains B T') :
    FiberEq (respOf B) T T' := (respOf_eq_free B h).trans (respOf_eq_free B h').symm

/-- On the admissible domain, an observable factors through the response iff it is constant. -/
theorem factorsOn_domain_iff {Z : Type} (B : Terminals b) (O : FTree b → Z) :
    FactorsOn (Contains B) (respOf B) O ↔ ∀ T T', Contains B T → Contains B T' → O T = O T' :=
  ⟨fun h T T' hT hT' => h T T' hT hT' (respOf_same_fiber B hT hT'),
   fun h T T' hT hT' _ => h T T' hT hT'⟩

/-- The root terminal set `{root}`. -/
def rootB (b : TreeN) : Terminals b := ⟨[[]], ⟨fun h => h, trivial⟩, ⟨[], Or.inl rfl⟩⟩

/-- The hull of the one-vertex list `{[c]}`. -/
def hullChild (c : Child b) : FTree b := hullOf [[c]] ⟨[c], Or.inl rfl⟩

theorem contains_hull (B : Terminals b) : Contains B (hull B) := fun _ hx => hull_contains B hx

theorem contains_hullChild (c : Child b) : Contains (rootB b) (hullChild c) := by
  intro x hx
  cases hx with
  | inl e => rw [e]; exact hullOf_root _ _
  | inr h => exact h.elim

theorem child_mem_hullChild (c : Child b) : InL [c] (hullChild c).verts :=
  hullOf_contains _ _ (Or.inl rfl)

theorem child_not_mem_rootHull (c : Child b) : ¬ InL [c] (hull (rootB b)).verts := by
  intro h
  obtain ⟨t, ht, ⟨l, hl⟩⟩ := (mem_hullOf _ _ [c]).mp h
  cases ht with
  | inl e =>
    rw [e] at hl
    cases l with
    | nil => exact nomatch hl
    | cons a l => exact nomatch hl
  | inr h => exact h.elim

/-- Vertex-membership observable. -/
def hasVertex (w : Word (Child b)) (T : FTree b) : Bool := memB w T.verts

/-- **CASE G**: different primitive subnetworks, identical free responses. -/
def subnetwork_collision (c : Child b) : Collision (respOf (rootB b)) (hasVertex [c]) :=
  ⟨hull (rootB b), hullChild c, respOf_same_fiber _ (contains_hull _) (contains_hullChild c),
   fun h => by
     have e1 : hasVertex [c] (hull (rootB b)) = false := memB_false (child_not_mem_rootHull c)
     have e2 : hasVertex [c] (hullChild c) = true := memB_true (child_mem_hullChild c)
     rw [e1, e2] at h
     exact nomatch h⟩

theorem vertices_not_from_response (c : Child b) :
    ¬ Factors (respOf (rootB b)) (hasVertex [c]) :=
  (subnetwork_collision c).not_factors

end RespInfo
end LocalStar
end
