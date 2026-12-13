import Kinematics.CompatibilityImports
import Mathlib.GroupTheory.SemidirectProduct
import Kinematics.Task10Compare
import Kinematics.Task10Causal

/-!
# Task 10, Branch 1 : the intrinsic affine / Poincaré structure

**Consumed Task 1–9 data.**  Only the additive group of the carrier `𝒮 = Task9.Spin` and the
intrinsic group `Task10.GLor` of `Task10Base`.  No new continuous primitive, no new bilinear
form, no topology, no differentiability, no orientation beyond the one already present in
`GLor`, no external coordinate system.

* **B1** `Transl = (𝒮,+)` (written multiplicatively as `Multiplicative 𝒮`, which is the same
  group), the action of `G_L` on it by additive automorphisms, and the semidirect product
  `G_P = Transl ⋊ G_L`.
* **B2** the affine carrier: `𝒮` acting on itself by translation is an `AddTorsor`; the
  origin-free formulation is the same structure, and `pact_conj_translate` proves that the
  transformation group is unchanged by a change of origin, i.e. no origin is distinguished.
* **B3** the affine action `(a,L)·x = a + L x`, its action law and its faithfulness.
* **B4** (only afterwards) the identification of `G_P` with `ℝ¹'³ ⋊ SO⁺(1,3)`.
-/

noncomputable section

open Task9 Matrix

namespace Task10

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
def glorAct : GLor →* MulAut Transl := linMulAut.comp GLor.subtype

@[simp] theorem glorAct_apply (F : GLor) (a : Spin) :
    Multiplicative.toAdd (glorAct F (Multiplicative.ofAdd a)) = (F : Spin ≃ₗ[ℝ] Spin) a := rfl

/-- **B1 (main definition).**  The intrinsic affine group of the branch. -/
abbrev GP : Type := Transl ⋊[glorAct] GLor

/-! ## B2 : the affine carrier

The carrier `𝒮` is a vector space; the corresponding affine (origin-free) object is a torsor
over `(𝒮,+)`.  The realization used here is `𝒮` acting on itself by translation, which *is* an
`AddTorsor` — the vector model with a chosen origin.  `pact_conj_translate` below shows that
the group `G_P` and its action are unchanged under a change of origin, so no origin is
distinguished by the structure; the origin-free formulation is mathematically equivalent. -/

/-- **B2.**  The additive carrier is an affine space (torsor) over itself. -/
@[instance_reducible] def eventTorsor : AddTorsor Spin Spin := inferInstance

/-! ## B3 : the affine action -/

/-- **B3 (definition).**  The intrinsic affine action `(a,L)·x = a + L x`. -/
def pact (g : GP) (x : Spin) : Spin :=
  Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) x

@[simp] theorem pact_mk (a : Spin) (F : GLor) (x : Spin) :
    pact ⟨Multiplicative.ofAdd a, F⟩ x = a + (F : Spin ≃ₗ[ℝ] Spin) x := rfl

/-- **B3.1.**  The identity acts trivially. -/
@[simp] theorem pact_one (x : Spin) : pact 1 x = x := by
  show (0 : Spin) + (1 : Spin ≃ₗ[ℝ] Spin) x = x
  simp

/-- **B3.2 (action law).** -/
theorem pact_mul (g h : GP) (x : Spin) : pact (g * h) x = pact g (pact h x) := by
  show Multiplicative.toAdd (g.left * glorAct g.right h.left)
      + ((g.right * h.right : GLor) : Spin ≃ₗ[ℝ] Spin) x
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
gives the action of the conjugate group element.  Hence the group of transformations does
not depend on the point chosen as origin: the vector realization introduces no preferred
origin. -/
theorem pact_conj_translate (a : Spin) (g : GP) (x : Spin) :
    pact (SemidirectProduct.inl (Multiplicative.ofAdd a) * g
        * (SemidirectProduct.inl (Multiplicative.ofAdd a))⁻¹) x
      = a + pact g (x - a) := by
  rw [pact_mul, pact_mul]
  have h1 : pact ((SemidirectProduct.inl (Multiplicative.ofAdd a) : GP))⁻¹ x = x - a := by
    show Multiplicative.toAdd (glorAct (1 : GLor) (Multiplicative.ofAdd a)⁻¹)
        + ((1 : GLor) : Spin ≃ₗ[ℝ] Spin) x = x - a
    show -a + x = x - a
    abel
  rw [h1]
  show a + ((1 : GLor) : Spin ≃ₗ[ℝ] Spin) (pact g (x - a)) = a + pact g (x - a)
  rfl

/-- **B3.5.**  The Task-9 order relation is invariant under the whole affine group: this is
the `G_P`-invariance requested in Branch 2. -/
theorem CLe_poincare (g : GP) (x y : Spin) : CLe x y ↔ CLe (pact g x) (pact g y) := by
  have h : pact g y - pact g x = (g.right : Spin ≃ₗ[ℝ] Spin) (y - x) := by
    show (Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) y)
        - (Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) x) = _
    rw [map_sub]; abel
  rw [CLe, CLe, h]
  exact GLor_cone g.right.2 (y - x)

/-- **B3.6.**  Likewise for the strict relation. -/
theorem CLt_poincare (g : GP) (x y : Spin) : CLt x y ↔ CLt (pact g x) (pact g y) := by
  have h : pact g y - pact g x = (g.right : Spin ≃ₗ[ℝ] Spin) (y - x) := by
    show (Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) y)
        - (Multiplicative.toAdd g.left + (g.right : Spin ≃ₗ[ℝ] Spin) x) = _
    rw [map_sub]; abel
  rw [CLt, CLt, h]
  exact GLor_intFuture g.right.2 (y - x)

/-! ## B4 : comparison with the standard Poincaré group (`STANDARD_IDENTIFICATION`)

Everything below mentions standard objects; nothing above does. -/

/-- The standard linear action of an invertible real `4 × 4` matrix on `ℝ⁴`. -/
def matToLin : (GL (Fin 4) ℝ) →* ((Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin 4 → ℝ)).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin (n := Fin 4) (R := ℝ)).toMonoidHom

/-- The standard action of `SO⁺(1,3)` on the translation group of `ℝ¹'³`. -/
def so13Act : Mink4.SO13Plus →* MulAut (Multiplicative (Fin 4 → ℝ)) :=
  linMulAut.comp (matToLin.comp Mink4.SO13Plus.subtype)

/-- The standard proper orthochronous Poincaré group. -/
abbrev PoincarePlus : Type := (Multiplicative (Fin 4 → ℝ)) ⋊[so13Act] Mink4.SO13Plus

/-- The Task-9 coordinate equivalence `𝒮 ≃ ℝ⁴`, as an isomorphism of translation groups. -/
def translEquiv : Transl ≃* Multiplicative (Fin 4 → ℝ) :=
  AddEquiv.toMultiplicative (spinToVec.toAddEquiv)

theorem toHerm_eq_coord (x : Spin) : toHerm x = Herm2.hermCoordEquiv (spinToVec x) := rfl

/-- The matrix attached to an element of `G_L` by the frozen Task-8/9 classification acts on
coordinates exactly as the carrier map acts on the carrier. -/
theorem spinToVec_GLor (F : GLor) (x : Spin) :
    spinToVec ((F : Spin ≃ₗ[ℝ] Spin) x)
      = Carrier.matOf (spinHermConj (F : Spin ≃ₗ[ℝ] Spin)) *ᵥ spinToVec x := by
  apply Herm2.hermCoordEquiv.injective
  rw [Carrier.hermCoordEquiv_matOf_mulVec, ← toHerm_eq_coord, ← toHerm_eq_coord,
    spinHermConj_apply, toHerm.symm_apply_apply]

theorem matrix_of_glorMulEquivSO13Plus (F : GLor) :
    (((glorMulEquivSO13Plus F : Mink4.SO13Plus) : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)
      = Carrier.matOf (spinHermConj (F : Spin ≃ₗ[ℝ] Spin)) := rfl

/-- **B4 (STANDARD_IDENTIFICATION).**  The intrinsic affine group `G_P = T ⋊ G_L` is
isomorphic to the proper orthochronous Poincaré group `ℝ¹'³ ⋊ SO⁺(1,3)`. -/
def gpMulEquivPoincare : GP ≃* PoincarePlus :=
  SemidirectProduct.congr translEquiv glorMulEquivSO13Plus (by
    intro F
    refine MulEquiv.ext fun a => ?_
    show spinToVec ((F : Spin ≃ₗ[ℝ] Spin) (Multiplicative.toAdd a))
      = (((glorMulEquivSO13Plus F : Mink4.SO13Plus) : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)
          *ᵥ spinToVec (Multiplicative.toAdd a)
    rw [matrix_of_glorMulEquivSO13Plus, spinToVec_GLor])

/-- **B4 (packaged).**  `G_P` is the Poincaré group; the structure is `DERIVED` from
`(𝒮,+)` and `G_L`, and the identification is a `STANDARD_IDENTIFICATION`. -/
theorem gp_standard_identification : Nonempty (GP ≃* PoincarePlus) := ⟨gpMulEquivPoincare⟩

end Task10
