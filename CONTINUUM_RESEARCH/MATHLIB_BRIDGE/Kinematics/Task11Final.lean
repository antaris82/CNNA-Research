import Kinematics.CompatibilityImports
import Kinematics.Task11CausalIntrinsic
import Kinematics.Task11ShellIntrinsic
import Kinematics.Task11BivectorLie
import Kinematics.Task11Topology
import Kinematics.Task11SmoothShell
import Kinematics.Task11HyperbolicMetric
import Kinematics.Task11HodgeEquivariance
import Kinematics.Task11HodgeSplit
import Kinematics.Task11LorentzClifford
import Kinematics.Task11CliffordHodgeBridge
import Kinematics.Task11OrientationBridge
import Kinematics.Task11Spin
import Kinematics.Task11HodgeDim
import Kinematics.Task11CliffordIso
import Kinematics.Task11Paravector
import Kinematics.Task11SpinDet
import Kinematics.Task11SpinSurj
import Kinematics.Task11SL2
import Kinematics.Task11IntrinsicDependencyAudit

/-!
# Task 11 : packaging, closure-status vocabulary, and axiom audit

This module collects the Task-11 endpoints, fixes the status vocabulary demanded by
obligation **B5**, and prints the axiom dependencies of every central theorem.

## B5 — the closure-status distinction

Task 10 must not be described as having proved that its branches are the unique or maximal
possible zero-new-input closure.  The two statuses are separated formally by
`Task11.ClosureStatus`, and the recorded value for Task 10 is

`Task11.task10ClosureStatus = REQUESTED_BRANCH_CLOSURE`,

*not* `EXHAUSTIVE_CLOSURE`: no theorem in this project asserts that no other canonical
branch exists, and none is claimed.  Accordingly no Task-11 theorem name or report
statement uses the words "maximal", "exactly all" or "exhaustive".
-/

noncomputable section

namespace Task11

/-! ## B5 : the closure-status vocabulary -/

/-- The two possible senses in which a branch collection can be "closed". -/
inductive ClosureStatus
  /-- The requested branch was constructed from existing data. -/
  | REQUESTED_BRANCH_CLOSURE
  /-- No other canonical branch exists — would require a genuine exhaustivity theorem. -/
  | EXHAUSTIVE_CLOSURE
  deriving DecidableEq, Repr

/-- **B5.**  What Task 10 (and Task 11) actually establish. -/
def task10ClosureStatus : ClosureStatus := ClosureStatus.REQUESTED_BRANCH_CLOSURE

/-- **B5.**  The stronger status is *not* claimed. -/
theorem task10ClosureStatus_ne_exhaustive :
    task10ClosureStatus ≠ ClosureStatus.EXHAUSTIVE_CLOSURE := by
  decide

/-! ## The Task-11 endpoints, in one statement -/

open Task9 Task10

/-- **Task 11, summary of the closed obligations.**  Each conjunct is proved elsewhere in
the project; this statement only records that they hold simultaneously.

1. chronological implies strict causal, and the two differ exactly on the null part (B1);
2. the intrinsic spatial reflection has determinant `-1`, giving comparison-free shell
   transitivity (B2);
3. `Λ²𝒮` carries an intrinsic Lie bracket transported along `Φ` (B4);
4. the shell tangent metric `-B` is positive definite (C4);
5. the Hodge operator is `G_L`-equivariant (D2);
6. the Clifford pseudoscalar implements the Hodge operator through `ι` (E3). -/
theorem task11_closed_obligations :
    (∀ x y : Spin, Chron x y → CStrict x y)
    ∧ LinearMap.det (spatialReflI : Spin →ₗ[ℝ] Spin) = -1
    ∧ (∀ a b : ⋀[ℝ]^2 Spin, Phi0 (bracketL a b) = ⁅Phi0 a, Phi0 b⁆)
    ∧ (∀ x : Spin, x ∈ Shell → ∀ v : Spin, v ∈ TangentAt x → v ≠ 0 → 0 < -BS v v)
    ∧ (∀ L : Spin ≃ₗ[ℝ] Spin, L ∈ GLor →
        (wedgeMap (L : Spin →ₗ[ℝ] Spin)).comp hodgeStar
          = hodgeStar.comp (wedgeMap (L : Spin →ₗ[ℝ] Spin)))
    ∧ (∀ z : ⋀[ℝ]^2 Spin, iota (hodgeStar z) = -(omega * iota z)) :=
  ⟨fun _ _ h => cstrict_of_chron h, spatialReflI_det,
    fun a b => Phi0_bracketL_lie a b,
    fun _ hx _ hv hv0 => tangent_pos_definite hx hv hv0,
    fun _ hL => hodge_equivariant hL,
    iota_hodgeStar⟩

/-- **Task 11, the obligations closed after the Phase-III/IV/V refinement.**  Each conjunct
is proved elsewhere in the project; this statement records that they hold simultaneously.

1. the two complexified Hodge eigenspaces have complex dimension `3` (D3);
2. the even Clifford algebra of the intrinsic quadratic form is isomorphic to `Cl₃(ℝ)`
   (E1);
3. reversion-fixed elements of `Cl₃(ℝ)` are exactly the paravectors, so a spin element
   acts on the carrier (V1);
4. that action lands in the intrinsic Lorentz group `G_L`, i.e. it preserves `N`, the
   square cone **and** the orientation, and *every* element of `G_L` arises this way
   (V2, V3). -/
theorem task11_refined_obligations :
    Module.finrank ℂ LamPlus = 3
    ∧ Module.finrank ℂ LamMinus = 3
    ∧ Function.Bijective (evenToCl3 : (CliffordAlgebra.even qN) →ₐ[ℝ] Cl3)
    ∧ (∀ z : Cl3, CliffordAlgebra.reverse (Q := q3) z = z ↔ ∃ p : Spin, z = spinToCl p)
    ∧ (∀ F : Spin ≃ₗ[ℝ] Spin,
        F ∈ GLor ↔ ∃ g : Cl3, ∃ hg : IsSpinElem g, spinLorEquiv hg = F) :=
  ⟨finrank_LamPlus, finrank_LamMinus, evenToCl3_bijective, reverse_fixed_iff_para,
    mem_GLor_iff_spinLor⟩

/-- **Task 11, Phase V, obligation V5 (packaged).**  The intrinsic spin group of `Cl₃(ℝ)`
is isomorphic, as a group, to `SL(2,ℂ)`; the induced action on the carrier is a surjection
onto the intrinsic Lorentz group `G_L`; and the kernel of that surjection is exactly
`{±1}`.

The isomorphism with `SL(2,ℂ)` is a *model-assisted* statement: the target is a matrix
group, and the faithful Task-9 representation `Task9.rho` is used to produce it.  The two
remaining conjuncts are the intrinsic ones. -/
theorem task11_V5_obligation :
    Nonempty (SpinGrp ≃* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    ∧ Function.Surjective spinCover
    ∧ (∀ u : SpinGrp, spinCover u = 1 ↔ ((u : Cl3ˣ) : Cl3) = 1 ∨ ((u : Cl3ˣ) : Cl3) = -1) :=
  task11_V5

end Task11

/-! ## Axiom audit for the central Task-11 theorems -/

-- Phase I
#print axioms Task11.cstrict_of_chron
#print axioms Task11.cstrict_not_imp_chron
#print axioms Task11.cstrict_iff_chron_or_null
#print axioms Task11.spatialReflI_det
#print axioms Task11.shell_transitiveI
#print axioms Task11.bivectorLieEquiv
#print axioms Task11.bracketL_wedge
#print axioms Task11.task10ClosureStatus_ne_exhaustive

-- Phase II
#print axioms Task11.carrier_isManifold
#print axioms Task11.hasFDerivAt_NS
#print axioms Task11.shell_isManifold
#print axioms Task11.tangent_pos_definite
#print axioms Task11.finrank_tangentAt
#print axioms Task11.shellEquivQuotient

-- Phase III
#print axioms Task11.hodge_equivariant
#print axioms Task11.hodge_anti_equivariant
#print axioms Task11.hodge_equivariance_needs_orientation
#print axioms Task11.hodge_complex_split

-- Phase IV
#print axioms Task11.evenToCl3_surjective
#print axioms Task11.iota_injective
#print axioms Task11.iota_hodgeStar
#print axioms Task11.orientation_z2_comparison

-- Phase III (refinement)
#print axioms Task11.finrank_LamPlus
#print axioms Task11.finrank_LamMinus

-- Phase IV (completion)
#print axioms Task11.evenToCl3_injective
#print axioms Task11.evenEquivCl3

-- Phase V
#print axioms Task11.spinAct_norm
#print axioms Task11.exists_para_decomp
#print axioms Task11.reverse_fixed_iff_para
#print axioms Task11.NS_spinLor
#print axioms Task11.spinLor_mem_coneS
#print axioms Task11.spinLorEquiv_mem_GLorWide
#print axioms Task11.spin_eq_product_of_squares
#print axioms Task11.spinLorEquiv_det
#print axioms Task11.spinLorEquiv_mem_GLor
#print axioms Task11.spinLor_surjective_onto_GLor
#print axioms Task11.mem_GLor_iff_spinLor
#print axioms Task11.kernel_exactly_pm_one
#print axioms Task11.isSpinElem_iff_det
#print axioms Task11.spinEquivSL2
#print axioms Task11.spinCover_surjective
#print axioms Task11.spinCover_kernel
#print axioms Task11.task11_V5
#print axioms Task11.task11_V5_obligation
#print axioms Task11.task11_refined_obligations

-- Summary
#print axioms Task11.task11_closed_obligations
