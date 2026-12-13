import Kinematics.CompatibilityImports
import Kinematics.Task8Intrinsic
import Kinematics.Task8Cone
import Kinematics.Task8Aut
import Kinematics.Task8Positivity
import Kinematics.Task7Final

/-!
# Task 8, Parts F, G1, J and K : assembly, audit and ledger

This file collects the Task-8 results into a small number of packaging theorems and runs
`#print axioms` on the central new statements.

* the **intrinsic chain** `(J,∘,1) → trJ → N_intr → B_intr` and `(J,∘,1) → 𝒞_J`, followed by
  `JordanConeAut`, is recorded in `intrinsic_chain`;
* the **standard comparison layer** — matrix trace, determinant, PSD, Minkowski form, future
  cone, `DetConeAut`, `SO⁺(1,3)` — is recorded separately in `standard_comparison_layer`;
* **G1** records the *downgraded* opposite-product statement: Jordan data do not determine
  the associative product, and the original and opposite products are two compatible ones;
  no classification is claimed;
* **F** records where the ambient associative multiplication is still used: only in proofs,
  never in the definitions of `trJ`, `Nintr`, `Bintr`, `ConeJ`, `JordanConeAut`.
-/

noncomputable section

open Matrix Complex Herm2 Mink4
open scoped ComplexOrder

namespace Task8

open Task7 (jH jordanL)
open Carrier (oneH)

/-! ## The intrinsic construction layer -/

/-- **Parts A–C, packaged.**  Every arrow of the intrinsic chain, by definition or by an
intrinsic theorem:

`(J, ∘, 1) → trJ → N_intr → B_intr`,  `(J, ∘, 1) → 𝒞_J`,  `(N_intr, 𝒞_J) → JordanConeAut`.

Each conjunct below mentions only Jordan data: the carrier `Herm`, the Jordan product `jH`,
its regular representation `jordanL`, the real trace of a linear endomorphism, and the
derived objects `trJ`, `Nintr`, `Bintr`, `ConeJ`. -/
theorem intrinsic_chain :
    (∀ H : Herm, trJ H = (LinearMap.trace ℝ Herm (jordanL H)) / 2) ∧
    (∀ H : Herm, Nintr H = (trJ H ^ 2 - trJ (jH H H)) / 2) ∧
    (∀ H K : Herm, Bintr H K = (Nintr (H + K) - Nintr H - Nintr K) / 2) ∧
    (∀ H : Herm, H ∈ ConeJ ↔ ∃ X : Herm, H = jH X X) ∧
    (∀ H : Herm, H ∈ ConeJ ↔ 0 ≤ trJ H ∧ 0 ≤ Nintr H) ∧
    (∀ F : Herm ≃ₗ[ℝ] Herm, F ∈ JordanConeAut ↔
      ((∀ H : Herm, Nintr (F H) = Nintr H) ∧ (∀ H : Herm, H ∈ ConeJ ↔ F H ∈ ConeJ) ∧
        LinearMap.det (F : Herm →ₗ[ℝ] Herm) = 1)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl, mem_coneJ_iff,
    fun _ => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩⟩

/-- **Parts A4/B2, packaged.**  The intrinsic form is symmetric, bilinear, nondegenerate and
has signature `(1,3)`; the intrinsic cone is a pointed convex cone containing `1` and not
`-1`. -/
theorem intrinsic_structure :
    (∀ H K : Herm, Bintr H K = Bintr K H) ∧
    (∀ H H' K : Herm, Bintr (H + H') K = Bintr H K + Bintr H' K) ∧
    (∀ (r : ℝ) (H K : Herm), Bintr (r • H) K = r * Bintr H K) ∧
    (∀ H : Herm, (∀ K, Bintr H K = 0) → H = 0) ∧
    (Bintr (Task7.basisElt 0) (Task7.basisElt 0) = 1 ∧
      ∀ i : Fin 4, i ≠ 0 → Bintr (Task7.basisElt i) (Task7.basisElt i) = -1) ∧
    ((0 : Herm) ∈ ConeJ ∧ oneH ∈ ConeJ ∧ -oneH ∉ ConeJ) ∧
    (∀ {H : Herm}, H ∈ ConeJ → ∀ {r : ℝ}, 0 ≤ r → r • H ∈ ConeJ) ∧
    (∀ {H K : Herm}, H ∈ ConeJ → K ∈ ConeJ → H + K ∈ ConeJ) ∧
    (∀ {H : Herm}, H ∈ ConeJ → -H ∈ ConeJ → H = 0) :=
  ⟨Bintr_symm, Bintr_add_left, Bintr_smul_left, fun _ h => Bintr_nondegenerate h,
    ⟨Bintr_pos_on_unit, Bintr_neg_on_space⟩,
    ⟨zero_mem_coneJ, one_mem_coneJ, neg_one_not_mem_coneJ⟩,
    fun hH _ hr => smul_mem_coneJ hH hr, fun hH hK => add_mem_coneJ hH hK,
    fun h₁ h₂ => coneJ_pointed h₁ h₂⟩

/-! ## The standard comparison layer -/

/-- **Standard identifications, packaged.**  Every theorem here compares an already defined
intrinsic object with a standard one; none of them is used in an intrinsic definition. -/
theorem standard_comparison_layer :
    (∀ H : Herm, trJ H = (Matrix.trace (H : M2)).re) ∧
    (∀ H : Herm, ((Nintr H : ℝ) : ℂ) = ((H : M2)).det) ∧
    (∀ T X Y Z T' X' Y' Z' : ℝ,
      Bintr (hermCoordEquiv ![T, X, Y, Z]) (hermCoordEquiv ![T', X', Y', Z'])
        = T * T' - X * X' - Y * Y' - Z * Z') ∧
    (ConeJ = {H : Herm | ((H : M2)).PosSemidef}) ∧
    (∀ T X Y Z : ℝ, hermCoordEquiv ![T, X, Y, Z] ∈ ConeJ ↔
      0 ≤ T ∧ 0 ≤ T ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2) ∧
    (JordanConeAut = Carrier.DetConeAut) ∧
    Nonempty (JordanConeAut ≃* Mink4.SO13Plus) ∧
    Nonempty (SpinLorentz.DetQuotient ≃* JordanConeAut) :=
  ⟨trJ_eq_matrix_trace, Nintr_eq_det, Bintr_coords, coneJ_eq_psd, mem_coneJ_coords,
    jordanConeAut_eq_detConeAut, ⟨jordanConeAut_mulEquiv_SO13Plus⟩,
    ⟨effectiveCongruence_mulEquiv_jordanConeAut⟩⟩

/-! ## Part C, packaged : what the intrinsic group is *not* -/

/-- **C1/C3, packaged.**  The intrinsic group is not the Jordan automorphism group (a boost
is norm- and cone-preserving but not Jordan-multiplicative), and the orientation condition is
not implied by norm and cone preservation (the `Y`-reflection is a counterexample). -/
theorem intrinsic_group_caveats :
    (¬ (∀ H K : Herm, boostAut 1 (jH H K) = jH (boostAut 1 H) (boostAut 1 K))) ∧
    (∃ F : Herm ≃ₗ[ℝ] Herm, F ∈ JordanConeAutWide ∧
      LinearMap.det (F : Herm →ₗ[ℝ] Herm) ≠ 1) ∧
    (∀ F : Herm ≃ₗ[ℝ] Herm, F ∈ JordanConeAutWide → 0 < Carrier.matOf F 0 0) :=
  ⟨boostAut_not_jordan_multiplicative one_ne_zero, orientation_not_derived,
    fun _ hF => (orthochronous_of_mem_wide hF).2⟩

/-! ## Part G1 : the opposite-product statement, downgraded -/

/-- **G1.**  What is actually proved about the associative envelope: the Jordan product is
recovered from either the original or the opposite associative product, and these two differ.
Hence the associative multiplication is **not determined** by the Jordan structure.  No
classification of *all* compatible associative products is claimed or proved. -/
theorem associative_product_not_determined :
    (∀ X Y : M2, Carrier.jordan X Y = (2 : ℂ)⁻¹ • (Task7.mulOp X Y + Task7.mulOp Y X)) ∧
      (∃ X Y : M2, Task7.mulOp X Y ≠ X * Y) :=
  Task7.jordan_not_determining_mul

/-! ## Part F : where associativity is still used -/

/--
**F (audit, in statement form).**  The definitions of `trJ`, `Nintr`, `Bintr`, `ConeJ` and
`JordanConeAut` use only the real carrier, the Jordan product and real linear algebra; this
is witnessed by `intrinsic_chain`, whose first four conjuncts are `rfl`.

The ambient associative multiplication is used only in *proofs*, and only for the following
statements about this concrete model, all of which are comparison theorems or model-specific
computations:

* `Task8.jordan_cayleyHamilton_intr` (via `Carrier.cayleyHamilton_two`);
* `Task8.trJ_eq_matrix_trace`, `Task8.Nintr_eq_det`, `Task8.coneJ_eq_psd`;
* the coordinate computations behind the signature and the cone description;
* the comparison with `DetConeAut`, `SO⁺(1,3)` and the congruence action.

The statement below records the two facts that make this audit meaningful: the Jordan square
coincides with the associative square in this model, and the Jordan product does not
determine the associative product. -/
theorem associativity_usage :
    (∀ H : M2, Carrier.jordan H H = H * H) ∧
      (∃ X Y : M2, Task7.mulOp X Y ≠ X * Y) :=
  ⟨Task7.jordan_self, Task7.mulOp_ne_mul⟩

/-! ## Part K : the changed entries of the assumption ledger -/

/-- **K (changed statuses, in theorem form).**  The four entries whose status changed with
respect to Task 7:

* the intrinsic Jordan trace is now `CANONICAL_FROM_PREVIOUS_DATA` by definition
  (`trJ`), with `trJ_eq_matrix_trace` as the comparison theorem;
* the quadratic norm is `DERIVED` from `trJ` alone (`Nintr`), with `Nintr_eq_det` as the
  comparison theorem;
* the square cone is now the primary cone (`ConeJ`), with `coneJ_eq_psd` as the comparison
  theorem;
* positivity of the cross-channel coefficient is `DERIVED` from definiteness of the
  involution (`Positivity.alpha_pos_of_star_definite`), and definiteness is
  `COUNTEREXAMPLE_SHOWS_NECESSARY` (`Positivity.deg_not_star_definite`,
  `Positivity.starG_not_definite`). -/
theorem ledger_changes :
    (∀ H : Herm, trJ H = (LinearMap.trace ℝ Herm (jordanL H)) / 2) ∧
    (∀ H : Herm, trJ H = (Matrix.trace (H : M2)).re) ∧
    (∀ H : Herm, Nintr H = (trJ H ^ 2 - trJ (jH H H)) / 2) ∧
    (∀ H : Herm, ((Nintr H : ℝ) : ℂ) = ((H : M2)).det) ∧
    (ConeJ = {H : Herm | ((H : M2)).PosSemidef}) ∧
    (¬ Positivity.StarDefinite Task7.Counterexample.Deg) ∧
    (∃ X : Herm2.M2, X ≠ 0 ∧ X * Task7.Counterexample.SignStar.starG X = 0) :=
  ⟨fun _ => rfl, trJ_eq_matrix_trace, fun _ => rfl, Nintr_eq_det, coneJ_eq_psd,
    Positivity.deg_not_star_definite, Positivity.starG_not_definite⟩

/-! ## Part L.9 : axiom report -/

#print axioms Task8.trJ_eq_matrix_trace
#print axioms Task8.Nintr_eq_det
#print axioms Task8.jordan_cayleyHamilton_intr
#print axioms Task8.Nintr_unique_of_cayleyHamilton
#print axioms Task8.Bintr_signature
#print axioms Task8.mem_coneJ_iff
#print axioms Task8.coneJ_eq_psd
#print axioms Task8.orientation_not_derived
#print axioms Task8.boostAut_not_jordan_multiplicative
#print axioms Task8.orthochronous_of_mem_wide
#print axioms Task8.jordanConeAut_eq_detConeAut
#print axioms Task8.jordanConeAut_mulEquiv_SO13Plus
#print axioms Task8.effectiveCongruence_mulEquiv_jordanConeAut
#print axioms Task8.Positivity.alpha_pos_of_star_definite
#print axioms Task8.Positivity.algEquiv_matrix_of_corners_of_star_definite
#print axioms Task8.StarForm.sigma_antimul_iff
#print axioms Task8.ComplexObstruction.sector_complex_structures_noncentral
#print axioms Task8.intrinsic_chain
#print axioms Task8.standard_comparison_layer

end Task8
