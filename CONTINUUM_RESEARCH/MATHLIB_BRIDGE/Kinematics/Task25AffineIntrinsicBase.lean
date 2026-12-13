import Kinematics.CompatibilityImports
import Mathlib.GroupTheory.SemidirectProduct
import Kinematics.Task10Base
import Kinematics.Task10Causal

/-!
# Task 25, Part 0 : a comparison-free repackaging of the intrinsic affine structure

`Kinematics.Task10Affine` contains both the intrinsic B1–B3 affine construction *and* the
downstream B4 standard-Poincaré comparison, and therefore imports `Task10Compare`.  Importing
it would contaminate an **import-level** intrinsic audit of Task 25 even though the B1–B3
proof terms themselves mention no comparison constant.

This module therefore reproduces the B1–B3 algebraic data verbatim (same definitions, same
formulas, no new mathematical datum) inside the `Task25` namespace, importing only the
genuinely comparison-free predecessors

* `Kinematics.Task10Base`   (the carrier `𝒮`, the intrinsic form `N_𝒮`, `B_𝒮`, the square
  cone `𝒞_𝒮`, and the intrinsic group `Task10.GLor`);
* `Kinematics.Task10Causal` (the intrinsic order relations `CLe`, `CLt`).

`Kinematics.Task25AffineCompatibility` (a *separate*, explicitly non-intrinsic module)
proves that this packaging is canonically isomorphic to the frozen `Task10.GP` together with
its action, so no mathematical content is duplicated, only Lean-level packaging.

Nothing in this file is new mathematics; the duplication is engineering isolation.

## Canonical smooth carrier (§3 of the task)

The carrier `𝒮 = ℝ × (Fin 3 → ℝ)` is a finite-dimensional real normed space, so its
topology, charted-space structure, smooth-manifold structure and additive Lie-group
structure are **canonical Mathlib instances**; they are recorded here by `inferInstance`
only (status `CANONICAL_INSTANCE`).
-/

noncomputable section

open Task9
open scoped Manifold ContDiff

namespace Task25

/-! ## Canonical smooth structure of the carrier (`CANONICAL_INSTANCE`) -/

/-- The carrier is a charted space over itself. -/
@[instance_reducible] def carrier_chartedSpace : ChartedSpace Spin Spin := inferInstance

/-- The carrier is a smooth manifold, modelled on itself. -/
theorem carrier_isManifold : IsManifold (modelWithCornersSelf ℝ Spin) ⊤ Spin := inferInstance

/-- The carrier is an additive Lie group: `TRANSLATION_LIE_GROUP: CANONICAL_INSTANCE`. -/
theorem carrier_lieAddGroup : LieAddGroup (modelWithCornersSelf ℝ Spin) ⊤ Spin := inferInstance

theorem carrier_finiteDimensional : FiniteDimensional ℝ Spin := inferInstance

theorem carrier_completeSpace : CompleteSpace Spin := inferInstance

/-! ## B1 : the translation group and the semidirect product -/

/-- The translation group of the branch: the additive group of the carrier itself, written
multiplicatively.  No separate translation space is postulated. -/
abbrev Transl : Type := Multiplicative Spin

/-- A real-linear automorphism of a module is in particular an automorphism of its additive
group; this is a group homomorphism. -/
def linMulAut {M : Type} [AddCommGroup M] [Module ℝ M] :
    (M ≃ₗ[ℝ] M) →* MulAut (Multiplicative M) where
  toFun L := AddEquiv.toMultiplicative L.toAddEquiv
  map_one' := by ext x; rfl
  map_mul' L K := by ext x; rfl

/-- **B1.**  Every `L ∈ G_L` acts on `T = (𝒮,+)` by an additive automorphism, functorially. -/
def glorAct : Task10.GLor →* MulAut Transl := linMulAut.comp Task10.GLor.subtype

@[simp] theorem glorAct_apply (F : Task10.GLor) (a : Spin) :
    Multiplicative.toAdd (glorAct F (Multiplicative.ofAdd a)) = (F : Spin ≃ₗ[ℝ] Spin) a := rfl

/-- **B1 (main definition).**  The intrinsic affine group of the branch. -/
abbrev GP : Type := Transl ⋊[glorAct] Task10.GLor

/-! ## B2 : the affine carrier -/

/-- **B2.**  The additive carrier is an affine space (torsor) over itself. -/
@[instance_reducible] def eventTorsor : AddTorsor Spin Spin := inferInstance

/-! ## B3 : the affine action -/

/-- **B3 (definition).**  The intrinsic affine action `(a,L)·x = a + L x`. -/
def pact (g : GP) (x : Spin) : Spin :=
  Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) x

@[simp] theorem pact_mk (a : Spin) (F : Task10.GLor) (x : Spin) :
    pact ⟨Multiplicative.ofAdd a, F⟩ x = a + (F : Spin ≃ₗ[ℝ] Spin) x := rfl

/-- **B3.1.**  The identity acts trivially. -/
@[simp] theorem pact_one (x : Spin) : pact 1 x = x := by
  show (0 : Spin) + (1 : Spin ≃ₗ[ℝ] Spin) x = x
  simp

/-- **B3.2 (action law).** -/
theorem pact_mul (g h : GP) (x : Spin) : pact (g * h) x = pact g (pact h x) := by
  show Multiplicative.toAdd (g.left * glorAct g.right h.left)
      + ((g.right * h.right : Task10.GLor) : Spin ≃ₗ[ℝ] Spin) x
    = Multiplicative.toAdd g.left
      + (g.right : Spin ≃ₗ[ℝ] Spin) (Multiplicative.toAdd h.left
        + (h.right : Spin ≃ₗ[ℝ] Spin) x)
  rw [map_add]
  show Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) (Multiplicative.toAdd h.left)
      + (g.right : Spin ≃ₗ[ℝ] Spin) ((h.right : Spin ≃ₗ[ℝ] Spin) x) = _
  rw [add_assoc]

/-- **B3.3 (faithfulness).**  The action has trivial kernel: `G_P` acts faithfully. -/
theorem pact_faithful {g : GP} (h : ∀ x : Spin, pact g x = x) : g = 1 := by
  have h0 : Multiplicative.toAdd g.left = 0 := by
    have := h 0
    simpa [pact] using this
  have hL : ∀ x : Spin, (g.right : Spin ≃ₗ[ℝ] Spin) x = x := by
    intro x
    have := h x
    rw [pact, h0, zero_add] at this
    exact this
  refine SemidirectProduct.ext ?_ ?_
  · exact h0
  · exact Subtype.ext (LinearEquiv.ext hL)

/-- **B3.4 (origin independence).**  Conjugating the action of `g` by the translation `a`
gives the action of the conjugate group element; the vector realization introduces no
preferred origin. -/
theorem pact_conj_translate (a : Spin) (g : GP) (x : Spin) :
    pact (SemidirectProduct.inl (Multiplicative.ofAdd a) * g
        * (SemidirectProduct.inl (Multiplicative.ofAdd a))⁻¹) x
      = a + pact g (x - a) := by
  rw [pact_mul, pact_mul]
  have h1 : pact ((SemidirectProduct.inl (Multiplicative.ofAdd a) : GP))⁻¹ x = x - a := by
    show Multiplicative.toAdd (glorAct (1 : Task10.GLor) (Multiplicative.ofAdd a)⁻¹)
        + ((1 : Task10.GLor) : Spin ≃ₗ[ℝ] Spin) x = x - a
    show -a + x = x - a
    abel
  rw [h1]
  show a + ((1 : Task10.GLor) : Spin ≃ₗ[ℝ] Spin) (pact g (x - a)) = a + pact g (x - a)
  rfl

/-- **B3.5.**  The intrinsic order relation is invariant under the whole affine group. -/
theorem CLe_poincare (g : GP) (x y : Spin) :
    Task10.CLe x y ↔ Task10.CLe (pact g x) (pact g y) := by
  have h : pact g y - pact g x = (g.right : Spin ≃ₗ[ℝ] Spin) (y - x) := by
    show (Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) y)
        - (Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) x) = _
    rw [map_sub]; abel
  rw [Task10.CLe, Task10.CLe, h]
  exact Task10.GLor_cone g.right.2 (y - x)

/-- **B3.6.**  Likewise for the strict relation. -/
theorem CLt_poincare (g : GP) (x y : Spin) :
    Task10.CLt x y ↔ Task10.CLt (pact g x) (pact g y) := by
  have h : pact g y - pact g x = (g.right : Spin ≃ₗ[ℝ] Spin) (y - x) := by
    show (Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) y)
        - (Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) x) = _
    rw [map_sub]; abel
  rw [Task10.CLt, Task10.CLt, h]
  exact Task10.GLor_intFuture g.right.2 (y - x)

end Task25
