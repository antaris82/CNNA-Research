module

@[expose] public section

/-!
# Task 15 — Part II. A constructive information-loss framework

For a construction map `F : X → Y` and an observable `O : X → Z`:

* `FiberEq F x x' := F x = F x'` — the fiber relation; an equivalence (`fiberEq_equivalence`).
* `FiberQ F := Quot (FiberEq F)` — the **fiber quotient**, formed with the kernel `Quot`; the
  canonical comparison `FiberQ.toY : FiberQ F → Y` is injective (`FiberQ.toY_injective`) and its
  image is exactly the image of `F` (`FiberQ.toY_image`).  No inverse `image F → FiberQ F` is
  constructed: that would require extracting a witness from an existential (a choice principle).
* `Factors F O := ∀ x x', F x = F x' → O x = O x'` — `O` is constant on the fibers of `F`.
  **Quotient factorization** (`factors_iff_quot`): `Factors F O` iff `O = Obar ∘ FiberQ.mk F`
  for some `Obar : FiberQ F → Z`; the descended observable `descend` is built with `Quot.lift`
  and is unique (`descend_unique`).  On the image of `F`, `Factors F O` is equivalent to the
  functionality of the relation `y ↦ {O x | F x = y}` (`factors_iff_functional`); no function on
  all of `Y` is claimed unless `F` has an explicit section (`global_of_section`).
* **Information-loss witnesses** (`Collision F O`): two inputs with equal images and different
  observable values.  A collision refutes `Factors F O` (`Collision.not_factors`) and any global
  factorization (`Collision.not_global`), and shows that `F` is not injective
  (`Collision.not_injective`).
* **Composition** (`X —F→ Y —G→ Z`): fibers of `F` are contained in fibers of `G ∘ F`
  (`fiberEq_comp`); every collision of `F` is a collision of `G ∘ F` (`Collision.comp`) — what
  `F` forgets cannot be recovered by post-processing; with injective `G` the fibers coincide
  (`fiberEq_comp_injective`).  Additional *external* data `E : X → W` (the paired map
  `pairMap F E`) can resolve a collision (`pairMap_injective_factors`); this is a different map,
  not a post-processing of `F`.

Everything is stated for arbitrary types; no choice principle is used.
-/

namespace LocalStar
namespace Info

variable {X Y Z W V : Type}

/-! ## Fibers -/

/-- The fiber relation of a map. -/
def FiberEq (F : X → Y) (x x' : X) : Prop := F x = F x'

theorem fiberEq_refl (F : X → Y) (x : X) : FiberEq F x x := rfl

theorem fiberEq_symm {F : X → Y} {x x' : X} (h : FiberEq F x x') : FiberEq F x' x := h.symm

theorem fiberEq_trans {F : X → Y} {x x' x'' : X} (h₁ : FiberEq F x x') (h₂ : FiberEq F x' x'') :
    FiberEq F x x'' := h₁.trans h₂

theorem fiberEq_equivalence (F : X → Y) : Equivalence (FiberEq F) :=
  ⟨fiberEq_refl F, fiberEq_symm, fiberEq_trans⟩

/-- Injectivity is triviality of all fibers. -/
theorem injective_iff_fibers (F : X → Y) :
    Function.Injective F ↔ ∀ x x', FiberEq F x x' → x = x' :=
  ⟨fun h _ _ e => h e, fun h _ _ e => h _ _ e⟩

/-- An explicit left inverse (reconstruction procedure) forces injectivity. -/
theorem injective_of_leftInv {F : X → Y} {g : Y → X} (h : ∀ x, g (F x) = x) :
    Function.Injective F := fun x x' e => by rw [← h x, ← h x', e]

/-- An explicit right inverse (section) forces surjectivity. -/
theorem surjective_of_rightInv {F : X → Y} {s : Y → X} (h : ∀ y, F (s y) = y) :
    Function.Surjective F := fun y => ⟨s y, h y⟩

/-- A map with an explicit two-sided inverse is bijective. -/
theorem bijective_of_inverse {F : X → Y} {g : Y → X} (h₁ : ∀ x, g (F x) = x)
    (h₂ : ∀ y, F (g y) = y) : Function.Injective F ∧ Function.Surjective F :=
  ⟨injective_of_leftInv h₁, surjective_of_rightInv h₂⟩

/-! ## The fiber quotient -/

/-- The fiber quotient `X / FiberEq F`, formed with the kernel quotient. -/
def FiberQ (F : X → Y) : Type := Quot (FiberEq F)

/-- The quotient projection. -/
def FiberQ.mk (F : X → Y) (x : X) : FiberQ F := Quot.mk _ x

/-- The canonical comparison map from the fiber quotient to the target. -/
def FiberQ.toY (F : X → Y) : FiberQ F → Y := Quot.lift F (fun _ _ h => h)

theorem FiberQ.toY_mk (F : X → Y) (x : X) : FiberQ.toY F (FiberQ.mk F x) = F x := rfl

theorem FiberQ.ind {F : X → Y} {motive : FiberQ F → Prop} (h : ∀ x, motive (FiberQ.mk F x))
    (q : FiberQ F) : motive q := Quot.ind h q

theorem FiberQ.sound {F : X → Y} {x x' : X} (h : F x = F x') : FiberQ.mk F x = FiberQ.mk F x' :=
  Quot.sound h

/-- **Exactness**: two inputs have the same class iff they have the same image. -/
theorem FiberQ.mk_eq_iff (F : X → Y) (x x' : X) : FiberQ.mk F x = FiberQ.mk F x' ↔ F x = F x' :=
  ⟨fun h => congrArg (FiberQ.toY F) h, FiberQ.sound⟩

/-- The comparison map is injective. -/
theorem FiberQ.toY_injective (F : X → Y) : Function.Injective (FiberQ.toY F) := by
  intro q q'
  induction q using FiberQ.ind with | h x => ?_
  induction q' using FiberQ.ind with | h x' => ?_
  exact fun e => FiberQ.sound e

/-- The image of the comparison map is exactly the image of `F`. -/
theorem FiberQ.toY_image (F : X → Y) (y : Y) : (∃ q, FiberQ.toY F q = y) ↔ ∃ x, F x = y := by
  constructor
  · intro ⟨q, hq⟩
    revert hq
    induction q using FiberQ.ind with | h x => exact fun hq => ⟨x, hq⟩
  · intro ⟨x, hx⟩
    exact ⟨FiberQ.mk F x, hx⟩

/-- The projection is surjective. -/
theorem FiberQ.mk_surjective (F : X → Y) : Function.Surjective (FiberQ.mk F) := by
  intro q
  induction q using FiberQ.ind with | h x => exact ⟨x, rfl⟩

/-! ## Factorization of observables -/

/-- `O` is constant on the fibers of `F`. -/
def Factors (F : X → Y) (O : X → Z) : Prop := ∀ x x', F x = F x' → O x = O x'

/-- The observable descended to the fiber quotient (`Quot.lift`). -/
def descend {F : X → Y} {O : X → Z} (h : Factors F O) : FiberQ F → Z := Quot.lift O h

theorem descend_mk {F : X → Y} {O : X → Z} (h : Factors F O) (x : X) :
    descend h (FiberQ.mk F x) = O x := rfl

/-- Uniqueness of the descended observable. -/
theorem descend_unique {F : X → Y} {O : X → Z} (h : Factors F O) (g : FiberQ F → Z)
    (hg : ∀ x, g (FiberQ.mk F x) = O x) (q : FiberQ F) : g q = descend h q := by
  induction q using FiberQ.ind with | h x => exact hg x

/-- **Quotient factorization principle.** -/
theorem factors_iff_quot (F : X → Y) (O : X → Z) :
    Factors F O ↔ ∃ g : FiberQ F → Z, ∀ x, g (FiberQ.mk F x) = O x := by
  constructor
  · intro h
    exact ⟨descend h, descend_mk h⟩
  · intro ⟨g, hg⟩ x x' e
    rw [← hg x, ← hg x', FiberQ.sound e]

/-- Equality of observable values is decided by the image, for factoring observables. -/
theorem Factors.eq {F : X → Y} {O : X → Z} (h : Factors F O) {x x' : X} (e : F x = F x') :
    O x = O x' := h x x' e

/-- **Reconstruction on the image** (relational form): `Factors F O` iff the relation
`y ↦ {O x | F x = y}` is functional on the image of `F`. -/
theorem factors_iff_functional (F : X → Y) (O : X → Z) :
    Factors F O ↔ ∀ y z z', (∃ x, F x = y ∧ O x = z) → (∃ x', F x' = y ∧ O x' = z') → z = z' := by
  constructor
  · intro h y z z' ⟨x, hx, hz⟩ ⟨x', hx', hz'⟩
    rw [← hz, ← hz']
    exact h x x' (hx.trans hx'.symm)
  · intro h x x' e
    exact h (F x) (O x) (O x') ⟨x, rfl, rfl⟩ ⟨x', e.symm, rfl⟩

/-- A global factorization always implies fiber constancy. -/
theorem factors_of_global {F : X → Y} {O : X → Z} {g : Y → Z} (h : ∀ x, O x = g (F x)) :
    Factors F O := fun x x' e => by rw [h x, h x', e]

/-- **Global factorization from an explicit section**: if `s` is a right inverse of `F`,
then a fiber-constant observable equals `(O ∘ s) ∘ F`. -/
theorem global_of_section {F : X → Y} {O : X → Z} {s : Y → X} (hs : ∀ y, F (s y) = y)
    (h : Factors F O) (x : X) : O x = O (s (F x)) :=
  h x (s (F x)) (hs (F x)).symm

/-- The identity observable factors exactly for injective maps. -/
theorem factors_id_iff (F : X → Y) : Factors F (fun x => x) ↔ Function.Injective F :=
  ⟨fun h _ _ e => h _ _ e, fun h _ _ e => h e⟩

/-! ## Information-loss witnesses -/

/-- A collision: equal images, different observable values. -/
structure Collision (F : X → Y) (O : X → Z) where
  x : X
  x' : X
  same : F x = F x'
  differ : O x ≠ O x'

theorem Collision.distinct {F : X → Y} {O : X → Z} (c : Collision F O) : c.x ≠ c.x' :=
  fun e => c.differ (congrArg O e)

/-- A collision refutes fiber constancy. -/
theorem Collision.not_factors {F : X → Y} {O : X → Z} (c : Collision F O) : ¬ Factors F O :=
  fun h => c.differ (h _ _ c.same)

/-- A collision refutes every global factorization `O = g ∘ F`. -/
theorem Collision.not_global {F : X → Y} {O : X → Z} (c : Collision F O) :
    ¬ ∃ g : Y → Z, ∀ x, O x = g (F x) :=
  fun ⟨_, hg⟩ => c.not_factors (factors_of_global hg)

/-- A collision refutes injectivity, and hence every left inverse. -/
theorem Collision.not_injective {F : X → Y} {O : X → Z} (c : Collision F O) :
    ¬ Function.Injective F := fun h => c.distinct (h c.same)

theorem Collision.no_leftInv {F : X → Y} {O : X → Z} (c : Collision F O) :
    ¬ ∃ g : Y → X, ∀ x, g (F x) = x :=
  fun ⟨_, hg⟩ => c.not_injective (injective_of_leftInv hg)

/-- Two distinct inputs with equal images are a collision for the identity observable. -/
def Collision.ofDistinct {F : X → Y} {x x' : X} (e : F x = F x') (hne : x ≠ x') :
    Collision F (fun x => x) := ⟨x, x', e, hne⟩

/-- Post-composing the observable keeps a collision if the difference survives. -/
def Collision.mapObs {F : X → Y} {O : X → Z} (c : Collision F O) (P : Z → W)
    (h : P (O c.x) ≠ P (O c.x')) : Collision F (fun x => P (O x)) := ⟨c.x, c.x', c.same, h⟩

/-! ## Composition -/

theorem fiberEq_comp (F : X → Y) (G : Y → Z) {x x' : X} (h : FiberEq F x x') :
    FiberEq (fun x => G (F x)) x x' := congrArg G h

/-- Fiber constancy for a composite implies it for the first map (finer fibers). -/
theorem factors_of_comp {F : X → Y} {G : Y → Z} {O : X → W} (h : Factors (fun x => G (F x)) O) :
    Factors F O := fun x x' e => h x x' (congrArg G e)

/-- **Lost information is not recovered by post-processing**: a collision of `F` is a collision
of `G ∘ F`. -/
def Collision.comp {F : X → Y} {O : X → W} (c : Collision F O) (G : Y → Z) :
    Collision (fun x => G (F x)) O := ⟨c.x, c.x', congrArg G c.same, c.differ⟩

/-- With injective `G`, the composite has exactly the fibers of `F`. -/
theorem fiberEq_comp_injective (F : X → Y) {G : Y → Z} (hG : Function.Injective G) (x x' : X) :
    FiberEq (fun x => G (F x)) x x' ↔ FiberEq F x x' :=
  ⟨fun h => hG h, fiberEq_comp F G⟩

/-- Composite reconstruction from explicit left inverses. -/
theorem leftInv_comp {F : X → Y} {G : Y → Z} {f : Y → X} {g : Z → Y} (hf : ∀ x, f (F x) = x)
    (hg : ∀ y, g (G y) = y) (x : X) : f (g (G (F x))) = x := by rw [hg, hf]

/-! ## Additional external information -/

/-- Pairing a construction with additional external data. -/
def pairMap (F : X → Y) (E : X → W) (x : X) : Y × W := (F x, E x)

/-- Adding data never coarsens the fibers. -/
theorem factors_pairMap {F : X → Y} {O : X → Z} (E : X → W) (h : Factors F O) :
    Factors (pairMap F E) O := fun x x' e => h x x' (congrArg Prod.fst e)

/-- If the paired map is injective, every observable factors through it. -/
theorem pairMap_injective_factors {F : X → Y} {E : X → W} (h : Function.Injective (pairMap F E))
    (O : X → Z) : Factors (pairMap F E) O := fun _ _ e => congrArg O (h e)

/-- Pair injectivity from a reconstruction statement. -/
theorem pairMap_injective_of {F : X → Y} {E : X → W}
    (h : ∀ x x', F x = F x' → E x = E x' → x = x') : Function.Injective (pairMap F E) :=
  fun x x' e => h x x' (congrArg Prod.fst e) (congrArg Prod.snd e)

/-- A collision of `F` resolved by the extra data: the observable factors through the pair
although it does not factor through `F`. -/
theorem collision_resolved {F : X → Y} {E : X → W} {O : X → Z} (c : Collision F O)
    (h : Function.Injective (pairMap F E)) : ¬ Factors F O ∧ Factors (pairMap F E) O :=
  ⟨c.not_factors, pairMap_injective_factors h O⟩

/-! ## Relations restricted to a domain -/

/-- Fiber constancy on a subdomain `D` (for constructions specified only on admissible inputs). -/
def FactorsOn (D : X → Prop) (F : X → Y) (O : X → Z) : Prop :=
  ∀ x x', D x → D x' → F x = F x' → O x = O x'

theorem factorsOn_of_factors {D : X → Prop} {F : X → Y} {O : X → Z} (h : Factors F O) :
    FactorsOn D F O := fun x x' _ _ e => h x x' e

/-- A collision inside the domain refutes fiber constancy on the domain. -/
theorem not_factorsOn {D : X → Prop} {F : X → Y} {O : X → Z} (c : Collision F O) (h₁ : D c.x)
    (h₂ : D c.x') : ¬ FactorsOn D F O := fun h => c.differ (h _ _ h₁ h₂ c.same)

/-- Fiber equality of two maps on a subdomain. -/
def SameFibersOn (D : X → Prop) (F : X → Y) (G : X → Z) : Prop :=
  ∀ x x', D x → D x' → (F x = F x' ↔ G x = G x')

/-- If two maps have the same fibers on `D`, each factors through the other on `D`. -/
theorem SameFibersOn.factorsOn {D : X → Prop} {F : X → Y} {G : X → Z} (h : SameFibersOn D F G) :
    FactorsOn D F G ∧ FactorsOn D G F :=
  ⟨fun x x' hx hx' e => (h x x' hx hx').mp e, fun x x' hx hx' e => (h x x' hx hx').mpr e⟩

end Info
end LocalStar
end
