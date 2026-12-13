module

public import LocalStar.InformationFibers
public import LocalStar.WordStructure
public import TreeNumbers.PathTriples

@[expose] public section

/-!
# Task 15 — Part V. Primitive path arithmetic: what `pathSum` preserves and forgets

The map is the Foundation's unit-edge sum `Word.pathSum : Word α → TreeN` (a fold over the
root edges, equal to depth by `Word.pathSum_eq_depth`).

**Preserved** (any alphabet): root distance (`pathSum_eq_depth`), concatenation length
(`pathSum_appL`), one unit per edge (`pathSum_cons`); the fibers are exactly the depth classes
(`pathSum_fiber_iff`).  For an inhabited alphabet `pathSum` is surjective with the explicit
section `n ↦ rep a n` (`pathSum_section`).

**Unary control** (`α = UnitChild`): `pathSum` is the identity of `TreeN = UnaryPath`
(`UnaryTree.pathSum_self`), hence a bijection with explicit two-sided inverse
(`unary_pathSum_bijective`), compatible with concatenation = path addition
(`unary_pathSum_appL`); every observable of unary words factors through it
(`unary_factors`) — the complete unary address is reconstructed (CASE B).

**Classification**: `pathSum` is injective **iff** any two letters are equal
(`pathSum_injective_iff`).

**Branching loss** (CASE C): two distinct letters give distinct one-edge root paths `[a] ≠ [c]`
with equal path length (`branch_collision`); for every positive length there are such collisions
(`branch_collision_rep`); for every finite arity `b ≥ 2` and for omega branching the first two
child letters provide them (`arity_collision`, `omega_collision`).  Consequently neither the
address nor the child label can be reconstructed from the path length (`label_not_factor`).
-/

open TreeN ListOps Word

namespace LocalStar
namespace PathInfo

open Info WordAlg

variable {α : Type}

/-! ## What is preserved -/

theorem pathSum_root : pathSum (root : Word α) = TreeN.zero := rfl

theorem pathSum_single (c : α) : pathSum [c] = TreeN.one := rfl

theorem pathSum_appL (u v : Word α) : pathSum (appL u v) = pathSum u + pathSum v := by
  rw [pathSum_eq_depth, pathSum_eq_depth, pathSum_eq_depth, depth_appL]

theorem pathSum_fiber_iff (u v : Word α) : FiberEq pathSum u v ↔ depth u = depth v := by
  show pathSum u = pathSum v ↔ depth u = depth v
  rw [pathSum_eq_depth, pathSum_eq_depth]

/-- Explicit section of `pathSum` for an inhabited alphabet. -/
theorem pathSum_section (a : α) (n : TreeN) : pathSum (rep a n) = n := pathSum_rep a n

theorem pathSum_surjective (a : α) : Function.Surjective (pathSum (α := α)) :=
  surjective_of_rightInv (pathSum_section a)

/-! ## The unary control -/

/-- The unary path length has the identity as two-sided inverse. -/
theorem unary_pathSum_bijective :
    Function.Injective (pathSum (α := UnitChild)) ∧ Function.Surjective (pathSum (α := UnitChild)) :=
  bijective_of_inverse (g := fun n => n) UnaryTree.pathSum_self UnaryTree.pathSum_self

/-- Unary concatenation is carried to path addition. -/
theorem unary_pathSum_appL (u v : Word UnitChild) : pathSum (appL u v) = u + v := by
  rw [UnaryTree.pathSum_self, unary_appL_eq_add]

/-- Every observable of unary words is reconstructible from the path length. -/
theorem unary_factors {Z : Type} (O : Word UnitChild → Z) : Factors pathSum O :=
  fun _ _ e => congrArg O (UnaryTree.count_unique e)

/-! ## Classification of injectivity -/

theorem depth_injective_of_trivial (htriv : ∀ a c : α, a = c) :
    (u v : Word α) → depth u = depth v → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm (succ_ne_zero _)
  | _ :: _, [], h => absurd h (succ_ne_zero _)
  | a :: u, c :: v, h => by
    rw [htriv a c, depth_injective_of_trivial htriv u v (succ_injective h)]

/-- **`pathSum` is injective iff the alphabet has no two distinct letters.** -/
theorem pathSum_injective_iff : Function.Injective (pathSum (α := α)) ↔ ∀ a c : α, a = c := by
  constructor
  · intro h a c
    have e := h (show pathSum [a] = pathSum [c] from rfl)
    injection e
  · intro htriv u v e
    exact depth_injective_of_trivial htriv u v ((pathSum_fiber_iff u v).mp e)

/-! ## Branching information loss -/

/-- **Two different one-edge root paths with the same path length.** -/
def branch_collision {a c : α} (h : a ≠ c) : Collision (pathSum (α := α)) (fun w => w) :=
  Collision.ofDistinct (x := [a]) (x' := [c]) rfl (fun e => h (by injection e))

theorem branch_collision_x {a c : α} (h : a ≠ c) : (branch_collision h).x = [a] := rfl
theorem branch_collision_x' {a c : α} (h : a ≠ c) : (branch_collision h).x' = [c] := rfl

/-- Collisions at every positive length: `a^(n+1) ≠ c^(n+1)`, same path length. -/
def branch_collision_rep {a c : α} (h : a ≠ c) (n : TreeN) :
    Collision (pathSum (α := α)) (fun w => w) :=
  Collision.ofDistinct (x := rep a (succ n)) (x' := rep c (succ n))
    (by rw [pathSum_rep, pathSum_rep]) (fun e => h (by injection e))

/-- The most recent child label (head letter, with default for the root). -/
def headLabel (d : α) : Word α → α
  | [] => d
  | a :: _ => a

/-- **The child label cannot be reconstructed from the path length.** -/
theorem label_not_factor {a c : α} (h : a ≠ c) : ¬ Factors (pathSum (α := α)) (headLabel a) :=
  Collision.not_factors ⟨[a], [c], rfl, h⟩

/-- The branching map is not injective. -/
theorem pathSum_not_injective {a c : α} (h : a ≠ c) : ¬ Function.Injective (pathSum (α := α)) :=
  (branch_collision h).not_injective

/-- Finite arity `b ≥ 2`: the first two child letters give a collision. -/
def arity_collision (b : TreeN) [AtLeastTwo b] : Collision (pathSum (α := Child b)) (fun w => w) :=
  branch_collision (TwoLetters.ne (α := Child b))

/-- Omega branching: the letters `0, 1` give a collision. -/
def omega_collision : Collision (pathSum (α := ChildOmega)) (fun w => w) :=
  branch_collision (TwoLetters.ne (α := ChildOmega))

/-- Arity one is the injective control among finite arities. -/
theorem arity_one_injective : Function.Injective (pathSum (α := Child TreeN.one)) :=
  pathSum_injective_iff.mpr fun a c => (Child.one_unique a).trans (Child.one_unique c).symm

/-- Arity two loses information. -/
theorem arity_two_not_injective : ¬ Function.Injective (pathSum (α := Child TreeN.two)) :=
  (@arity_collision TreeN.two ⟨TreeN.lt_succ_self TreeN.one⟩).not_injective

/-- The edge-level fold forgets the edges: two different one-edge root paths have the same
unit-edge sum. -/
theorem unitSum_forgets_edges {a c : α} (h : a ≠ c) :
    [edgeTo root a] ≠ [edgeTo root c] ∧ unitSum [edgeTo root a] = unitSum [edgeTo root c] :=
  ⟨fun e => h (by injection e with e1; exact congrArg Edge.sym e1), rfl⟩

end PathInfo
end LocalStar
end
