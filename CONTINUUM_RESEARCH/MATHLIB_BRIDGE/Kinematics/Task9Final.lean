import Kinematics.CompatibilityImports
import Kinematics.Task9Freeze
import Kinematics.Task9Wide
import Kinematics.Task9SpinFactor
import Kinematics.Task9Clifford
import Kinematics.Task9Pauli

/-!
# Task 9 : final packaging and axiom audit

This file packages the Task-9 results into the exact dependency chains that the final report
(`REPORT_TASK9_FINAL.md`) cites, and runs `#print axioms` on the central theorems.

Chains established:

* **Part A (frozen).** `Task9.frozen_chain` — the Task-8 intrinsic layer
  `(𝒥,∘,1) → tr_𝒥 → N_intr → B_intr`, `(𝒥,∘,1) → 𝒞_𝒥`,
  `(N_intr, 𝒞_𝒥, orientation) → JordanConeAut ≅ SO⁺(1,3)`, with the standard identifications
  `N_intr = det`, `𝒞_𝒥 = PSD`, `B_intr = Minkowski` occurring only afterwards.
* **Part B.** `Task9.orientation_is_a_C2_choice` — the wide (norm + cone preserving) group has
  determinant sign `±1`, the sign map is a surjective homomorphism onto `C₂` with kernel the
  proper group, so orientation is a discrete component selection.
* **Parts C–D.** `Task9.real_lorentz_carrier_chain` — the purely real spin factor
  `𝒮 = ℝ ⊕ ℝ³` is a unital Jordan algebra, Jordan-isomorphic to `Herm₂(ℂ)`, transporting
  trace, norm, bilinear form and square cone; its centroid is `ℝ·I`, so `𝒮` carries no
  internal central complex structure.
* **Parts E–G.** `Task9.real_clifford_complex_chain` — the real Clifford envelope of
  `(ℝ³,⟪·,·⟫)` symmetrises to the spin-factor Jordan product, its pseudoscalar satisfies
  `ω² = -1` and is central, the centre is exactly `ℝ ⊕ ℝω ≅ ℂ`, `Cl₃(ℝ) ≅ M₂(ℂ)` with
  `ρ(ω) = iI`, and reversion corresponds to the Hermitian adjoint.
* **Part J.** `Task9.central_sq_neg_one_eq_pm_omega` — the *only* central square roots of `-1`
  in `Cl₃(ℝ)` are `±ω`; so the complex structure is derived from real data, canonically up to
  conjugation `ω ↦ -ω`.
-/

noncomputable section

open Matrix Herm2 CliffordAlgebra Complex

namespace Task9

/-! ## Part J : the derived complex structure is canonical up to conjugation -/

theorem complexToCenter_I : complexToCenter Complex.I = omega := by
  show (Complex.I).re • (1 : Cl3) + (Complex.I).im • omega = omega
  simp

/-- **J2.**  The central square roots of `-1` in the real Clifford envelope are exactly the
two pseudoscalars `±ω`.  Hence a central complex structure exists on `Cl₃(ℝ)` and is unique
up to the conjugation `ω ↦ -ω`; it is *derived* from the real Euclidean data, not assumed. -/
theorem central_sq_neg_one_eq_pm_omega (x : Cl3) (hcent : ∀ y : Cl3, x * y = y * x)
    (hx : x * x = -1) : x = omega ∨ x = -omega := by
  obtain ⟨z, rfl⟩ := (center_isomorphic_complex.2 x).1 hcent
  have hinj := center_isomorphic_complex.1
  have hz : z * z = -1 := by
    apply hinj
    rw [map_mul, hx, map_neg, map_one]
  have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination hz - this
  rcases mul_eq_zero.1 hfac with h | h
  · left
    rw [sub_eq_zero.1 h, complexToCenter_I]
  · right
    have hzi : z = -Complex.I := by linear_combination h
    rw [hzi, map_neg, complexToCenter_I]

/-! ## Part B packaged -/

/-- **B1–B3.**  Orientation is a discrete component selection: on the wide intrinsic group
(norm preserving and cone preserving, no orientation condition) the real determinant is
`±1`, the sign is a group homomorphism whose kernel is exactly the proper group, and it is
surjective, so the quotient is `C₂`. -/
theorem orientation_is_a_C2_choice :
    (∀ F : Herm ≃ₗ[ℝ] Herm, F ∈ Task8.JordanConeAutWide →
        LinearMap.det (F : Herm →ₗ[ℝ] Herm) = 1 ∨
        LinearMap.det (F : Herm →ₗ[ℝ] Herm) = -1) ∧
    eps.ker = properInWide ∧
    Function.Surjective eps ∧
    Nat.card (Task8.JordanConeAutWide ⧸ properInWide) = 2 :=
  ⟨fun _ hF => det_eq_one_or_neg_one_of_wide hF, eps_ker, eps_surjective, card_wideQuotient⟩

/-! ## Parts C–D packaged -/

/-- **C1–C4 and D1–D2.**  The purely real Lorentz carrier chain. -/
theorem real_lorentz_carrier_chain :
    -- C1 : `𝒮` is a real unital commutative Jordan algebra
    (∀ x y : Spin, sJ x y = sJ y x) ∧
    (∀ x : Spin, sJ sOne x = x) ∧
    (∀ x y : Spin, sJ (sJ x y) (sJ x x) = sJ x (sJ y (sJ x x))) ∧
    -- C2 : Jordan equivalence with the Task-8 carrier
    (∀ x y : Spin, toHerm (sJ x y) = Task7.jH (toHerm x) (toHerm y)) ∧
    -- C3 : transport of the intrinsic structures
    (∀ x : Spin, Task8.trJ (toHerm x) = strS x) ∧
    (∀ x : Spin, Task8.Nintr (toHerm x) = NS x) ∧
    (∀ x y : Spin, Task8.Bintr (toHerm x) (toHerm y) = BS x y) ∧
    toHerm '' ConeS = Task8.ConeJ ∧
    -- D1–D2 : the centroid contains no complex structure
    (∀ T : Spin →ₗ[ℝ] Spin, IsCentroid T → ∃ r : ℝ, ∀ x, T x = r • x) ∧
    (∀ T : Spin →ₗ[ℝ] Spin, IsCentroid T → T.comp T ≠ -LinearMap.id) :=
  ⟨sJ_comm, sJ_one_left, sJ_jordan, toHerm_sJ, toHerm_trJ, toHerm_Nintr, toHerm_Bintr,
    coneS_image, centroid_eq_scalars, no_complex_structure_in_centroid⟩

/-! ## Parts E–G packaged -/

/-- **E1–E4, F1–F3, G1–G4.**  The real Clifford envelope chain. -/
theorem real_clifford_complex_chain :
    -- E1 : symmetrised Clifford product = spin-factor Jordan product
    (∀ x y : Spin,
      (2 : ℝ)⁻¹ • (spinToCl x * spinToCl y + spinToCl y * spinToCl x) = spinToCl (sJ x y)) ∧
    -- E2 : the embedded spin factor generates the envelope
    Algebra.adjoin ℝ (Set.range spinToCl) = ⊤ ∧
    -- E3 : the pseudoscalar squares to -1 and is central
    omega * omega = -1 ∧
    (∀ x : Cl3, omega * x = x * omega) ∧
    -- E3 : the exact centre is ℝ ⊕ ℝω ≅ ℂ
    (∀ x : Cl3, (∀ y : Cl3, x * y = y * x) ↔ ∃ z : ℂ, x = complexToCenter z) ∧
    Function.Injective complexToCenter ∧
    -- E4 / G2 : orientation reversal and reversion flip the pseudoscalar
    cle 1 * cle 0 * cle 2 = -omega ∧
    reverse (Q := q3) omega = -omega ∧
    -- F2 : Cl₃(ℝ) ≅ M₂(ℂ)
    Function.Bijective rho ∧
    -- F3 : the pseudoscalar maps to the central complex unit
    rho omega = Complex.I • (1 : M2) ∧
    -- G3 : reversion is the Hermitian adjoint
    (∀ x : Cl3, rho (reverse (Q := q3) x) = (rho x)ᴴ) ∧
    -- G4 : definiteness
    (∀ x : Cl3, x * reverse (Q := q3) x = 0 → x = 0) :=
  ⟨clifford_jordan, adjoin_spinToCl_eq_top, omega_sq, omega_central,
    center_isomorphic_complex.2, center_isomorphic_complex.1, omega_swap01, reverse_omega,
    ⟨rho_injective, rho_surjective⟩, rho_omega, rho_reverse, star_definite⟩

/-! ## Part H packaged -/

/-- **H1–H2.**  The Task-6/7/8 sector data is reproduced inside the real Clifford envelope by
a unit vector and an orthogonal unit vector: complementary self-adjoint idempotents together
with a cross channel whose support and normalisation relations are *consequences* of
orthonormality. -/
theorem sectors_from_orthonormal_data :
    pSec * pSec = pSec ∧ qSec * qSec = qSec ∧ pSec + qSec = 1 ∧
    pSec * qSec = 0 ∧ qSec * pSec = 0 ∧
    reverse (Q := q3) pSec = pSec ∧ reverse (Q := q3) qSec = qSec ∧
    pSec * eCross = eCross ∧ eCross * qSec = eCross ∧
    eCross * eCross = 0 ∧
    eCross * reverse (Q := q3) eCross = pSec ∧
    reverse (Q := q3) eCross * eCross = qSec :=
  ⟨pSec_idem, qSec_idem, pSec_add_qSec, pSec_mul_qSec, qSec_mul_pSec, reverse_pSec,
    reverse_qSec, eCross_support.1, eCross_support.2, eCross_sq, eCross_star, star_eCross_mul⟩

end Task9

/-! ## Part O.10 : axiom audit -/

section AxiomAudit

#print axioms Task9.frozen_chain
#print axioms Task9.orientation_is_a_C2_choice
#print axioms Task9.wideQuotientEquivC2
#print axioms Task9.real_lorentz_carrier_chain
#print axioms Task9.spin_jordan_equiv_herm
#print axioms Task9.complex_scalars_not_needed_for_carrier
#print axioms Task9.centroid_eq_scalars
#print axioms Task9.no_complex_structure_in_centroid
#print axioms Task9.real_clifford_complex_chain
#print axioms Task9.clifford_jordan
#print axioms Task9.omega_sq
#print axioms Task9.omega_central
#print axioms Task9.center_Cl3
#print axioms Task9.center_isomorphic_complex
#print axioms Task9.cliffordEquivM2
#print axioms Task9.rho_omega
#print axioms Task9.rho_reverse
#print axioms Task9.star_definite
#print axioms Task9.central_sq_neg_one_eq_pm_omega
#print axioms Task9.sectors_from_orthonormal_data
#print axioms Task9.clifford_universal

end AxiomAudit
