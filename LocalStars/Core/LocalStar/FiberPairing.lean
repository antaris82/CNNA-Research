module

public import LocalStar.InformationRefinement

@[expose] public section

/-!
# Task 17 — Part IX (item 34). When does an added observable refine a fiber relation?

Generic statements for arbitrary types; they only use `InformationFibers` and
`InformationRefinement`.  For maps `F : X → Y` and `E : X → W` on a common source write
`FiberEq (F, E)` for the fiber relation of the pair map `pairMap F E`.

* `FiberEq (F, E)` always refines `FiberEq F` (`pair_refines`).
* The two relations **coincide iff `E` factors through `F`** (`pair_same_iff_factors`): adding
  data that are already determined by `F` changes nothing.
* The refinement is **strict exactly when there is a collision** of `F` for the observable `E`:
  a `Collision F E` produces an explicit pair identified by `F` and separated by `(F, E)`
  (`strict_of_collision`), and conversely every such pair is a collision (`collision_of_strict`).
* On a domain `D`: the same statements relative to `D` (`pair_same_on_iff`).
* Two observables have the same fibers iff each factors through the other
  (`sameFibers_iff_factors_both`).

No choice principle is used; "strict" always means an explicit witness pair.
-/

namespace LocalStar
namespace Info

variable {X Y Z W V : Type}

/-- The paired fibers refine the fibers of the first component. -/
theorem pair_refines (F : X → Y) (E : X → W) {x x' : X} (h : FiberEq (pairMap F E) x x') :
    FiberEq F x x' := congrArg Prod.fst h

/-- The paired fibers refine the fibers of the second component. -/
theorem pair_refines_right (F : X → Y) (E : X → W) {x x' : X} (h : FiberEq (pairMap F E) x x') :
    FiberEq E x x' := congrArg Prod.snd h

/-- The paired fiber relation is the intersection of the two fiber relations. -/
theorem pair_fiber_iff (F : X → Y) (E : X → W) (x x' : X) :
    FiberEq (pairMap F E) x x' ↔ FiberEq F x x' ∧ FiberEq E x x' :=
  ⟨fun h => ⟨pair_refines F E h, pair_refines_right F E h⟩, fun h => by
    show (F x, E x) = (F x', E x')
    rw [h.1, h.2]⟩

/-- **No new information iff factorization**: the fibers of `(F, E)` and of `F` coincide exactly
when `E` is constant on the fibers of `F`. -/
theorem pair_same_iff_factors (F : X → Y) (E : X → W) :
    (∀ x x', FiberEq (pairMap F E) x x' ↔ FiberEq F x x') ↔ Factors F E :=
  ⟨fun h x x' e => pair_refines_right F E ((h x x').mpr e),
   fun h x x' => ⟨pair_refines F E, fun e => (pair_fiber_iff F E x x').mpr ⟨e, h x x' e⟩⟩⟩

/-- **Strict refinement from a collision**: an explicit pair identified by `F` and separated by
`(F, E)`. -/
theorem strict_of_collision {F : X → Y} {E : X → W} (c : Collision F E) :
    FiberEq F c.x c.x' ∧ ¬ FiberEq (pairMap F E) c.x c.x' :=
  ⟨c.same, fun h => c.differ (pair_refines_right F E h)⟩

/-- Conversely, every pair witnessing strictness is a collision. -/
def collision_of_strict {F : X → Y} {E : X → W} {x x' : X} (h1 : FiberEq F x x')
    (h2 : ¬ FiberEq (pairMap F E) x x') : Collision F E :=
  ⟨x, x', h1, fun e => h2 ((pair_fiber_iff F E x x').mpr ⟨h1, e⟩)⟩

/-- A collision refutes equality of the fiber relations. -/
theorem not_same_of_collision {F : X → Y} {E : X → W} (c : Collision F E) :
    ¬ ∀ x x', FiberEq (pairMap F E) x x' ↔ FiberEq F x x' :=
  fun h => c.not_factors ((pair_same_iff_factors F E).mp h)

/-- The same dichotomy on a domain `D`. -/
theorem pair_same_on_iff (D : X → Prop) (F : X → Y) (E : X → W) :
    SameFibersOn D (pairMap F E) F ↔ FactorsOn D F E :=
  ⟨fun h x x' hx hx' e => pair_refines_right F E ((h x x' hx hx').mpr e),
   fun h x x' hx hx' => ⟨pair_refines F E, fun e =>
     (pair_fiber_iff F E x x').mpr ⟨e, h x x' hx hx' e⟩⟩⟩

/-- Two maps have the same fibers iff each factors through the other. -/
theorem sameFibers_iff_factors_both (F : X → Y) (G : X → Z) :
    (∀ x x', FiberEq F x x' ↔ FiberEq G x x') ↔ Factors F G ∧ Factors G F :=
  ⟨fun h => ⟨fun x x' e => (h x x').mp e, fun x x' e => (h x x').mpr e⟩,
   fun h x x' => ⟨h.1 x x', h.2 x x'⟩⟩

/-- An injective first component makes every added observable redundant. -/
theorem factors_of_injective {F : X → Y} (hF : Function.Injective F) (E : X → W) : Factors F E :=
  fun _ _ e => congrArg E (hF e)

end Info
end LocalStar
end
