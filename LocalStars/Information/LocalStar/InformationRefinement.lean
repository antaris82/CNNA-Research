module

public import LocalStar.InformationFibers

@[expose] public section

/-!
# Task 16 — Part IX (items 39–40). Refinement of information fibers and supplementary data

Generic statements for arbitrary types (no LocalStar mathematical imports beyond
`InformationFibers`).  All proofs are constructive; in particular no statement of the form
"not injective on the image, hence an explicit collision exists" is used.

**Composition (item 40).**  For `X --F--> Y --G--> Z` the fibers of `F` refine those of `G ∘ F`
(`Info.fiberEq_comp`).  The two fiber relations coincide iff `G` is injective on the image of `F`
(`sameFibers_iff_injOnImage`).  A strict-loss claim is recorded by an explicit witness
(`NewLoss`), which refutes the equality of the fiber relations (`newLoss_not_same`).

**Supplementary data (item 39).**  The pair map `x ↦ (F x, E x)` is injective on a domain `D`
iff `E` separates every `F`-fiber inside `D` (`pairInjOn_iff`).  Coarser supplementary data cannot
succeed where finer data fail (`pairInjOn_of_coarser`), and every collision of a pair map is a
collision for all coarser supplementary data (`collision_coarser`).
-/

namespace LocalStar
namespace Info

variable {X Y Z W V : Type}

/-! ## Composition of information loss -/

/-- A witness that `G` loses information beyond `F`: two inputs with distinct `F`-values that `G`
identifies. -/
def NewLoss (F : X → Y) (G : Y → Z) : Prop := ∃ x x', G (F x) = G (F x') ∧ F x ≠ F x'

/-- `G` is injective on the image of `F`. -/
def InjOnImage (F : X → Y) (G : Y → Z) : Prop := ∀ x x', G (F x) = G (F x') → F x = F x'

/-- **The fiber relations of `F` and `G ∘ F` coincide iff `G` is injective on the image of `F`.** -/
theorem sameFibers_iff_injOnImage (F : X → Y) (G : Y → Z) :
    (∀ x x', FiberEq F x x' ↔ FiberEq (fun x => G (F x)) x x') ↔ InjOnImage F G :=
  ⟨fun h x x' e => (h x x').mpr e, fun h x x' => ⟨fiberEq_comp F G, h x x'⟩⟩

/-- An explicit new collision refutes the equality of the fiber relations. -/
theorem newLoss_not_same {F : X → Y} {G : Y → Z} (h : NewLoss F G) : ¬ InjOnImage F G := by
  intro hi
  obtain ⟨x, x', e, hne⟩ := h
  exact hne (hi x x' e)

/-- No new loss when the second map is globally injective. -/
theorem injOnImage_of_injective (F : X → Y) {G : Y → Z} (hG : Function.Injective G) :
    InjOnImage F G := fun _ _ e => hG e

/-- A collision of `G` between two values in the image of `F` is a new loss. -/
theorem newLoss_of_collision {F : X → Y} {G : Y → Z} {x x' : X} (e : G (F x) = G (F x'))
    (hne : F x ≠ F x') : NewLoss F G := ⟨x, x', e, hne⟩

/-! ## Supplementary data on a domain -/

/-- Injectivity on a domain. -/
def InjOn (D : X → Prop) (F : X → Y) : Prop := ∀ x x', D x → D x' → F x = F x' → x = x'

/-- **Pair injectivity is fiberwise separation.** -/
theorem pairInjOn_iff (D : X → Prop) (F : X → Y) (E : X → W) :
    InjOn D (pairMap F E) ↔ ∀ x x', D x → D x' → F x = F x' → E x = E x' → x = x' :=
  ⟨fun h x x' hx hx' e1 e2 => h x x' hx hx' (by
      show (F x, E x) = (F x', E x')
      rw [e1, e2]),
   fun h x x' hx hx' e => h x x' hx hx' (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

/-- **Coarser data cannot succeed where finer data fail**: if `E` factors through `E'` and the pair
with `E` is injective on `D`, so is the pair with `E'`. -/
theorem pairInjOn_of_coarser {D : X → Prop} {F : X → Y} {E : X → W} {E' : X → V} (g : V → W)
    (hg : ∀ x, E x = g (E' x)) (h : InjOn D (pairMap F E)) : InjOn D (pairMap F E') :=
  (pairInjOn_iff D F E').mpr fun x x' hx hx' e1 e2 =>
    (pairInjOn_iff D F E).mp h x x' hx hx' e1 (by rw [hg x, hg x', e2])

/-- A collision of the pair map with `E'` is a collision for every coarser `E = g ∘ E'`. -/
def collision_coarser {F : X → Y} {E : X → W} {E' : X → V} {O : X → Z} (g : V → W)
    (hg : ∀ x, E x = g (E' x)) (c : Collision (pairMap F E') O) : Collision (pairMap F E) O :=
  ⟨c.x, c.x', by
    have e1 : F c.x = F c.x' := congrArg Prod.fst c.same
    have e2 : E' c.x = E' c.x' := congrArg Prod.snd c.same
    show (F c.x, E c.x) = (F c.x', E c.x')
    rw [e1, hg c.x, hg c.x', e2], c.differ⟩

/-- Trivial control: the identity observable always reconstructs. -/
theorem pairInjOn_id (D : X → Prop) (F : X → Y) : InjOn D (pairMap F (fun x => x)) :=
  fun _ _ _ _ e => congrArg Prod.snd e

end Info
end LocalStar
end
