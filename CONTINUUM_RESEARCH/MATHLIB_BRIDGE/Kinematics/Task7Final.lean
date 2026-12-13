import Kinematics.CompatibilityImports
import Kinematics.Task6Final
import Kinematics.Task7Trace
import Kinematics.Task7Polarization
import Kinematics.Task7Cone
import Kinematics.Task7Sectors
import Kinematics.Task7Counterexamples
import Kinematics.Task7ComplexStructure
import Kinematics.Task7Star
import Kinematics.Task7Jordan

/-!
# Task 7 : the integrated non-circularity ledger

Nothing new is proved here beyond the assembly; every component is a theorem of one of the
Task-7 files (or, for the last link, of Task 6).

**Positive chain (Part A/B + the Task-6 group theorem).**
Starting from the associative product and the Jordan product on the Hermitian carrier — with
*no* Lorentz group, no determinant-preserving group and no imported order relation:

1. the trace is the trace of the Jordan regular representation (`Task7.trace_from_jordan`);
2. the quadratic norm `N_J` is the *unique* Cayley–Hamilton coefficient
   (`Task7.existsUnique_NJ`) and equals `((tr H)² − tr(H ∘ H))/2` (`det_eq_trace_formula_jordan`);
3. its polarization `B_J` is a symmetric nondegenerate real bilinear form with Gram matrix
   `diag(1,−1,−1,−1)` (`Task7.BJ_gram`, `Task7.BJ_nondegenerate`);
4. the cone of Jordan squares is exactly the PSD cone (`Task7.squareCone_eq_psd`) and is
   characterized by `tr H ≥ 0 ∧ N_J(H) ≥ 0` (`Task7.psd_iff_trace_and_norm_nonneg`);
   it is pointed, contains `I` and not `−I`, so the *ordered Jordan* data orient it;
5. only then does the Task-6 theorem
   `Carrier.DetConeAut ≃* Mink4.SO13Plus` get attached; that group is defined by preservation
   of the (now derived) norm and cone, never by Lorentz invariance.

**Negative results (Parts C–F).**  The remaining conjuncts record what is *not* derivable:
positivity of the cross-channel normalization, one-dimensional corners, the central complex
structure (unique only up to `±`), and the associative product itself (opposite-product
ambiguity).
-/

noncomputable section

open Matrix Complex
open scoped ComplexOrder

namespace Task7

/-! ## The positive chain -/

/-- **Task 7, positive chain.**  Trace ⟹ quadratic norm ⟹ bilinear form of signature `(1,3)`
⟹ positive cone ⟹ (Task 6) the intrinsic norm-and-cone automorphism group is `SO⁺(1,3)`.

Every arrow is proved without reference to any group, and in particular without reference to
any group defined by determinant preservation. -/
theorem reconstruction_chain :
    -- 1. trace from the Jordan regular representation
    (∀ H : Herm2.Herm,
      LinearMap.trace ℝ Herm2.Herm (jordanL H) = 2 * (Matrix.trace (H : Herm2.M2)).re) ∧
    -- 2. the quadratic norm is the unique Cayley–Hamilton coefficient, and is a trace formula
    (∀ H : Herm2.M2, ∃! n : ℂ,
      H * H - (Matrix.trace H) • H + n • (1 : Herm2.M2) = 0) ∧
    (∀ H : Herm2.M2,
      H.det = ((Matrix.trace H) ^ 2 - Matrix.trace (Carrier.jordan H H)) / 2) ∧
    -- 3. its polarization is symmetric, nondegenerate, with Gram matrix diag(1,-1,-1,-1)
    ((∀ H K : Herm2.Herm, BJ H K = BJ K H) ∧
      (∀ H : Herm2.Herm, (∀ K, BJ H K = 0) → H = 0) ∧
      (∀ i j : Fin 4, BJ (basisElt i) (basisElt j)
        = if i = j then (if i = 0 then (1 : ℝ) else -1) else 0)) ∧
    -- 4. the cone of Jordan squares is the PSD cone, described by trace and norm, and oriented
    (SquareCone = {H : Herm2.M2 | H.PosSemidef} ∧
      (∀ H : Herm2.Herm, ((H : Herm2.M2)).PosSemidef ↔
        0 ≤ (Matrix.trace (H : Herm2.M2)).re ∧ 0 ≤ NJr H) ∧
      (1 : Herm2.M2) ∈ SquareCone ∧ (-1 : Herm2.M2) ∉ SquareCone) ∧
    -- 5. only now: the intrinsic norm-and-cone automorphism group is SO⁺(1,3) (Task 6)
    Nonempty (Carrier.DetConeAut ≃* Mink4.SO13Plus) :=
  ⟨trace_from_jordan, existsUnique_NJ, det_eq_trace_formula_jordan,
    ⟨BJ_symm, fun _ h => BJ_nondegenerate h, BJ_gram⟩,
    ⟨squareCone_eq_psd, psd_iff_trace_and_norm_nonneg, one_mem_squareCone,
      neg_one_not_mem_squareCone⟩,
    ⟨Carrier.detConeAut_mulEquiv_SO13Plus⟩⟩

/-! ## The negative ledger -/

/-- **Task 7, negative ledger.**  The four irreducible points found in Parts C–F.

1. *Cross-channel normalization is not automatic*: there is a four-dimensional complex
   `*`-algebra with complementary self-adjoint sectors, one-dimensional corners and a nonzero
   cross element `e` with `e e† = 0`, so no rescaling of `e` normalizes it.
2. *The sign of the normalization is not automatic either*: with an indefinite involution one
   gets `e e† = (−1) • p`, again unnormalizable.
3. *Rank two must be assumed somewhere*: in `M₃(ℂ)` with a rank-two projection `p`, the element
   `e e†` is not a scalar multiple of `p`, so the one-dimensional corner hypothesis is what
   encodes "rank two".
4. *The associative product is not determined by the Jordan product*: the opposite product has
   the same unit and the same symmetrization but is a different multiplication. -/
theorem negative_ledger :
    (∀ c : ℂ, (c • Counterexample.Deg.e) * star (c • Counterexample.Deg.e)
        ≠ Counterexample.Deg.p) ∧
    (∀ c : ℂ, (c • Herm2.E12) * Counterexample.SignStar.starG (c • Herm2.E12) ≠ Herm2.PP) ∧
    (∀ c : ℂ, Counterexample.Rank3.e * star Counterexample.Rank3.e
        ≠ c • Counterexample.Rank3.p) ∧
    ((∀ X Y : Herm2.M2,
        Carrier.jordan X Y = (2 : ℂ)⁻¹ • (mulOp X Y + mulOp Y X)) ∧
      ∃ X Y : Herm2.M2, mulOp X Y ≠ X * Y) :=
  ⟨Counterexample.Deg.no_normalization, Counterexample.SignStar.no_normalization,
    Counterexample.Rank3.e_mul_star_e_not_scalar, jordan_not_determining_mul⟩

/-- **Task 7, reformulation ledger.**  Two reductions that are only equivalences.

1. A complex algebra structure on a real algebra is the same thing as a central square root of
   `−1` (Part D1, both directions); for `M₂(ℂ)` such a root is unique up to sign (D2), so the
   complex scalars are *reformulated*, not derived.
2. `M₂(ℂ)` is generated as a real associative algebra by its Hermitian part (Part F2), so the
   associative envelope is not larger than `M₂(ℂ)`; but by `negative_ledger` it is not unique
   either. -/
theorem reformulation_ledger :
    ((algebraMap ℂ Herm2.M2 Complex.I) * (algebraMap ℂ Herm2.M2 Complex.I) = -1 ∧
      ∀ x : Herm2.M2,
        (algebraMap ℂ Herm2.M2 Complex.I) * x = x * (algebraMap ℂ Herm2.M2 Complex.I)) ∧
    (∀ J : Herm2.M2, (∀ X : Herm2.M2, J * X = X * J) →
      (J * J = -1 ↔ J = Complex.I • (1 : Herm2.M2) ∨ J = (-Complex.I) • (1 : Herm2.M2))) ∧
    Algebra.adjoin ℝ {X : Herm2.M2 | X.IsHermitian} = ⊤ :=
  ⟨ComplexStructure.complex_gives_central_J, fun J h => ComplexStructure.central_sqrt_neg_one_unique J h,
    adjoin_hermitian_eq_top⟩

/-! ## Axiom audit -/

#print axioms trace_from_jordan
#print axioms existsUnique_NJ
#print axioms det_eq_trace_formula_jordan
#print axioms trace_unique_of_normalized
#print axioms BJ_gram
#print axioms BJ_nondegenerate
#print axioms squareCone_eq_psd
#print axioms psd_iff_trace_and_norm_nonneg
#print axioms orientation_canonical_from_jordan
#print axioms Sectors.orthogonal_of_complementary
#print axioms Sectors.alpha_eq_beta
#print axioms Sectors.algEquiv_matrix_of_corners
#print axioms Counterexample.Deg.not_starAlgEquiv_matrix
#print axioms ComplexStructure.central_sqrt_neg_one_unique
#print axioms ComplexStructure.quaternion_relations
#print axioms StarRecon.RealForm.sigma_unique
#print axioms StarRecon.star_determined_by_matrixUnits
#print axioms adjoin_hermitian_eq_top
#print axioms jordan_not_determining_mul
#print axioms reconstruction_chain
#print axioms negative_ledger
#print axioms reformulation_ledger

end Task7
