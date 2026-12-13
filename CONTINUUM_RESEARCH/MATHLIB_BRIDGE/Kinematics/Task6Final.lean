import Kinematics.CompatibilityImports
import Kinematics.Task6Carrier
import Kinematics.Task6Cone
import Kinematics.Task6Aut
import Kinematics.Task6Actions
import Kinematics.Task6Jordan
import Kinematics.Task6Rigidity
import Kinematics.Task6MatrixUnits
import Kinematics.Task6Complex

/-!
# Task 6, Sections 32–37 : the integrated dependency chain

This file packages the verified chain of Task 6.  Nothing new is proved here beyond the
assembly; every component is a theorem proved in the preceding files.

The two chains are kept **separate** on purpose (Section 36), because combining them would
create a false circular derivation:

* **Chain I (canonicity + conditional uniqueness of the action).**
  `(M₂(ℂ), †)` ⟹ canonical self-adjoint real form ⟹ canonical positive cone; and, within the
  explicitly delimited class of invertible two-sided actions `H ↦ A H R`, preservation of
  self-adjointness + determinant + positive cone forces `R = A†`; the resulting effective
  congruence group is the intrinsic determinant-and-cone automorphism group of the carrier,
  which is `SO⁺(1,3)`.

* **Chain II (equivalent reconstruction of the carrier).**
  Two complementary self-adjoint sectors plus one normalized complex cross-unit generate a
  `*`-algebra isomorphic to `M₂(ℂ)`, whose self-adjoint part has the unique form
  `a p + z e + z̄ e† + t q` with quadratic norm `a t − |z|²`, restricting at `z = 0` to the
  `1+1` split carrier with `ε := p − q`, `ε² = 1`, `N(u p + v q) = u v`.

Chain II is an *equivalence*, not an assumption reduction: Section 24 supplies the converse
witness inside `M₂(ℂ)`.
-/

noncomputable section

open Matrix Complex Mink4 SpinLorentz
open scoped ComplexOrder

namespace Task6

/-! ## Chain I : canonical carrier, canonical cone, forced action, intrinsic group -/

/-- **Chain I, step 1 (canonical).**  Once `(M₂(ℂ), †)` is fixed, the Hermitian carrier is the
fixed-point real form of the involution, every matrix decomposes uniquely as `H + iK` with
`H, K` self-adjoint, and the involution is recovered from that real form. -/
theorem chainI_carrier_canonical :
    (∀ X : Carrier.M2, X ∈ selfAdjoint Carrier.M2 ↔ X.IsHermitian) ∧
    (∀ X : Carrier.M2, X = Carrier.herPart X + Complex.I • Carrier.antiPart X) ∧
    (∀ τ : Carrier.M2 → Carrier.M2,
      (∀ X Y, τ (X + Y) = τ X + τ Y) →
      (∀ (c : ℂ) (X : Carrier.M2), τ (c • X) = (starRingEnd ℂ c) • τ X) →
      (∀ H : Carrier.M2, H.IsHermitian → τ H = H) →
      ∀ X, τ X = Xᴴ) :=
  ⟨Carrier.selfAdjoint_eq_Herm, Carrier.hermitian_decomposition,
    Carrier.star_unique_from_realForm⟩

/-- **Chain I, step 2 (canonical).**  `GL(2,ℂ)` is the unit group of the ambient algebra. -/
theorem chainI_GL_is_units :
    Matrix.GeneralLinearGroup (Fin 2) ℂ = Carrier.M2ˣ := Carrier.GL_eq_units

/-- **Chain I, step 3 (canonical).**  The positive semidefinite cone is intrinsic, is preserved
by every congruence, and is *exactly* the future Minkowski cone in the coordinates already
proved in Task 3. -/
theorem chainI_cone_canonical :
    (∀ {A : Carrier.M2}, IsUnit A → ∀ H : Carrier.M2, H.PosSemidef ↔ (A * H * Aᴴ).PosSemidef) ∧
    (∀ T X Y Z : ℝ, (Herm2.hMat T X Y Z).PosSemidef ↔
      (0 ≤ T ∧ 0 ≤ T ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2)) :=
  ⟨fun hA H => Carrier.psd_congruence_iff hA H, Carrier.psd_iff_futureCone⟩

/-- **Chain I, step 4 (conditionally forced).**  Within the explicitly delimited class of
invertible two-sided algebraic actions `H ↦ A H R`, preservation of self-adjointness, of the
determinant and of the positive cone forces `R = A†`.

*Proof boundary.*  This is uniqueness **within that class only**; nothing is claimed about
nonlinear or non-two-sided actions. -/
theorem chainI_action_forced (A R : GL2C) (hA : A ∈ DetPreservingCongruence)
    (hherm : ∀ H : Carrier.M2, H.IsHermitian → ((A : Carrier.M2) * H * (R : Carrier.M2)).IsHermitian)
    (hdet : ∀ H : Carrier.M2, H.IsHermitian → ((A : Carrier.M2) * H * (R : Carrier.M2)).det = H.det)
    (hcone : ∀ H : Carrier.M2, H.PosSemidef → ((A : Carrier.M2) * H * (R : Carrier.M2)).PosSemidef) :
    (R : Carrier.M2) = (A : Carrier.M2)ᴴ :=
  Action.congruence_unique_among_twoSided_det_cone_actions A R hA hherm hdet hcone

/-- **Chain I, step 5 (derived).**  The effective determinant-preserving congruence group is
*directly* isomorphic (via `[A] ↦ (H ↦ A H A†)`) to the intrinsic orientation-preserving
determinant-and-positive-cone automorphism group of the carrier, and that group is
`SO⁺(1,3)`. -/
def chainI_effective_group : DetQuotient ≃* Carrier.DetConeAut :=
  Carrier.effectiveCongruence_mulEquiv_detConeAut

/-- **Chain I, step 5' (derived).** -/
def chainI_intrinsic_group_is_SO13Plus : Carrier.DetConeAut ≃* Mink4.SO13Plus :=
  Carrier.detConeAut_mulEquiv_SO13Plus

/-- **Chain I, rigidity (Section 18).**  The Minkowski form is the unique `SO⁺(1,3)`-invariant
bilinear form on the carrier up to a real scale.

*Proof boundary.*  The group was itself obtained from determinant preservation, so this is a
consistency/rigidity theorem, not a noncircular origin theorem for the determinant. -/
theorem chainI_form_rigidity (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, IsSO13Plus L →
      ∀ v w : Fin 4 → ℝ, (L *ᵥ v) ⬝ᵥ (S *ᵥ (L *ᵥ w)) = v ⬝ᵥ (S *ᵥ w)) :
    ∃ c : ℝ, S = c • J4 :=
  Carrier.invariant_bilinear_unique_up_to_scale S hinv

/-! ## Chain II : equivalent matrix-unit reconstruction of the carrier -/

section ChainII

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

/-- **Chain II, step 1 (equivalent reconstruction).**  Two complementary nonzero self-adjoint
idempotent sectors together with one normalized complex cross-unit generate a subalgebra
isomorphic to `M₂(ℂ)`; the isomorphism intertwines `†` with `*`. -/
def chainII_generated_algebra (d : MatrixUnits.Data B) :
    Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) :=
  d.generatedSubalg_algEquiv_matrix

/-- **Chain II, step 1' (equivalent reconstruction).**  Under the explicit generation
hypothesis, the whole ambient algebra is `M₂(ℂ)`. -/
def chainII_whole_algebra (d : MatrixUnits.Data B)
    (hgen : Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) = ⊤) :
    Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] B :=
  d.algEquivOfGenerates hgen

/-- **Chain II, step 2.**  The self-adjoint part of the generated algebra is exactly
`a p + z e + z̄ f + t q` with `a, t` real. -/
theorem chainII_selfAdjoint_coordinates (d : MatrixUnits.Data B) (a b c z : ℂ) :
    star (a • d.p + b • d.e + c • d.f + z • d.q) = a • d.p + b • d.e + c • d.f + z • d.q ↔
      (starRingEnd ℂ) a = a ∧ c = (starRingEnd ℂ) b ∧ (starRingEnd ℂ) z = z :=
  d.hermitian_coordinates a b c z

/-- **Chain II, step 3.**  The `z = 0` diagonal self-adjoint restriction is exactly the `1+1`
split carrier: `ε := p − q` squares to `1` and the norm degenerates to `u v`. -/
theorem chainII_split_restriction (d : MatrixUnits.Data B) :
    d.eps * d.eps = 1 ∧ ∀ u v : ℝ,
      (!![(u : ℂ), 0; (starRingEnd ℂ) (0 : ℂ), (v : ℂ)]).det = ((u * v : ℝ) : ℂ) :=
  ⟨d.eps_sq, MatrixUnits.norm_diagonal⟩

/-- **Chain II, step 4 (converse witness, Section 24).**  The concrete matrix units of
`M₂(ℂ)` satisfy every abstract axiom, so the two presentations are *equivalent* and neither is
a strict weakening of the other. -/
def chainII_converse_witness : MatrixUnits.Data (Matrix (Fin 2) (Fin 2) ℂ) :=
  MatrixUnits.matrixData

end ChainII

/-! ## Section 36 : the integrated dependency theorem -/

/-- **Section 36.**  The strongest verified chain of Task 6, in one statement.

The five conjuncts are, in order:

1. the Hermitian carrier is the fixed-point real form of `†` (canonical);
2. the positive cone is intrinsic, congruence-stable, and equals the future Minkowski cone
   (canonical);
3. within the specified class of invertible two-sided actions, self-adjointness + determinant
   + cone preservation force the right factor to be `A†` (conditionally unique);
4. the resulting effective congruence group is the intrinsic carrier automorphism group and is
   `SO⁺(1,3)` (derived);
5. the abstract matrix-unit system reconstructs `M₂(ℂ)` and, at `z = 0`, the `1+1` split
   carrier (equivalent reconstruction).

Conjunct 5 is deliberately stated as an equivalence and is *not* chained onto 1–4. -/
theorem dependency_theorem :
    -- 1. canonical carrier
    (∀ X : Carrier.M2, X ∈ selfAdjoint Carrier.M2 ↔ X.IsHermitian) ∧
    -- 2. canonical cone, identified with the future Minkowski cone
    (∀ T X Y Z : ℝ, (Herm2.hMat T X Y Z).PosSemidef ↔
      (0 ≤ T ∧ 0 ≤ T ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2)) ∧
    -- 3. conditional uniqueness of the *-congruence action
    (∀ A R : GL2C, A ∈ DetPreservingCongruence →
      (∀ H : Carrier.M2, H.IsHermitian →
        ((A : Carrier.M2) * H * (R : Carrier.M2)).IsHermitian) →
      (∀ H : Carrier.M2, H.IsHermitian →
        ((A : Carrier.M2) * H * (R : Carrier.M2)).det = H.det) →
      (∀ H : Carrier.M2, H.PosSemidef →
        ((A : Carrier.M2) * H * (R : Carrier.M2)).PosSemidef) →
      (R : Carrier.M2) = (A : Carrier.M2)ᴴ) ∧
    -- 4. the effective group is the intrinsic carrier automorphism group, and is SO⁺(1,3)
    (Nonempty (DetQuotient ≃* Carrier.DetConeAut) ∧
      Nonempty (Carrier.DetConeAut ≃* Mink4.SO13Plus)) ∧
    -- 5. matrix-unit reconstruction (an equivalence, with converse witness)
    (∀ {B : Type} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
        (d : MatrixUnits.Data B),
      Nonempty (Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ]
        Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B)) ∧ d.eps * d.eps = 1) := by
  refine ⟨Carrier.selfAdjoint_eq_Herm, Carrier.psd_iff_futureCone, ?_,
    ⟨⟨Carrier.effectiveCongruence_mulEquiv_detConeAut⟩,
      ⟨Carrier.detConeAut_mulEquiv_SO13Plus⟩⟩, ?_⟩
  · intro A R hA hherm hdet hcone
    exact Action.congruence_unique_among_twoSided_det_cone_actions A R hA hherm hdet hcone
  · intro B _ _ _ _ d
    exact ⟨⟨d.generatedSubalg_algEquiv_matrix⟩, d.eps_sq⟩

/-! ## Section 37 : axiom audit -/

#print axioms Carrier.hermitian_decomposition
#print axioms Carrier.star_unique_from_realForm
#print axioms Carrier.psd_iff_futureCone
#print axioms Carrier.posDef_iff_futureTimelike
#print axioms Carrier.orthochronous_iff_preserves_futureCone
#print axioms Carrier.detConeAut_mulEquiv_SO13Plus
#print axioms Carrier.effectiveCongruence_mulEquiv_detConeAut
#print axioms Action.twoSided_hermitian_forces_star_rightFactor
#print axioms Action.twoSided_action_scalar_character
#print axioms Action.congruence_unique_among_twoSided_det_cone_actions
#print axioms Carrier.invariant_bilinear_unique_up_to_scale
#print axioms Carrier.cayleyHamilton_selfAdjoint
#print axioms Carrier.det_polarization
#print axioms MatrixUnits.Data.matrixUnit_relations
#print axioms MatrixUnits.Data.linearIndependent
#print axioms MatrixUnits.Data.generatedSubalg_algEquiv_matrix
#print axioms MatrixUnits.Data.hermitian_coordinates
#print axioms MatrixUnits.matrixData
#print axioms Carrier.realSym2_det_signature
#print axioms Carrier.center_eq_complexScalars
#print axioms Carrier.central_sq_eq_neg_one
#print axioms Task6.dependency_theorem

end Task6
