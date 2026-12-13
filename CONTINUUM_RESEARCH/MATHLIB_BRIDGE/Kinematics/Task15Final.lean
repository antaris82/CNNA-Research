import Kinematics.CompatibilityImports
import Kinematics.Task15Carrier
import Kinematics.Task15Forms
import Kinematics.Task15Hodge2Form
import Kinematics.Task15Maxwell
import Kinematics.Task15Action
import Kinematics.Task15Phase
import Kinematics.Task15Null
import Kinematics.Task15Spinor
import Kinematics.Task15Quantization

/-!
# Task 15 : packaging, dependency vocabulary, and axiom audit

This module collects the Task-15 endpoints, fixes the classification vocabulary demanded by
the task statement, records the classification actually assigned to each audited object, and
prints the axiom dependencies of every central theorem.

The prose analysis lives in `REPORT_TASK15_LOCAL_FIELD_ACCESSIBILITY.md`; the Lean source
below is authoritative for every claim of formal closure.
-/

noncomputable section

namespace Task15

open Task9 Task10
open scoped Manifold
open scoped ContDiff

/-! ## The dependency vocabulary -/

/-- The classification vocabulary imposed by the Task-15 statement. -/
inductive DepStatus
  /-- Data already present in the frozen baseline as an unexplained given. -/
  | INHERITED_PRIMITIVE
  /-- Obtained from earlier data by a theorem, with no choice involved. -/
  | DERIVED
  /-- Built from earlier data by a construction that involves no choice. -/
  | CANONICAL_CONSTRUCTION
  /-- The canonical instance, on existing data, of a general notion. -/
  | CANONICAL_INSTANCE
  /-- Determined up to a finite set of alternatives (e.g. an orientation). -/
  | DISCRETE_CHOICE
  /-- A dictionary entry relating an intrinsic object to a standard model. -/
  | STANDARD_IDENTIFICATION
  /-- Established with the help of a comparison model rather than intrinsically. -/
  | COMPARISON_ASSISTED
  /-- Mathematically available, but not formalized here (a library/effort gap). -/
  | NOT_YET_FORMALIZED
  /-- Provably underdetermined by the existing data. -/
  | NEW_INPUT_REQUIRED
  /-- Status not decided by this task. -/
  | OPEN
  deriving DecidableEq, Repr

/-- The two statuses that must never be conflated. -/
theorem not_formalized_ne_new_input :
    DepStatus.NOT_YET_FORMALIZED ≠ DepStatus.NEW_INPUT_REQUIRED := by decide

/-! ### The three candidate primitives of §3 -/

/-- `1+3` dimensionality: derived, via `finrank_carrier_split`, from the inherited
three-dimensional Euclidean datum. -/
def dimensionStatus : DepStatus := DepStatus.DERIVED

/-- Smooth manifold structure: the canonical instance carried by a finite-dimensional real
vector space (`carrier_isManifold`); no manifold primitive is added. -/
def manifoldStatus : DepStatus := DepStatus.CANONICAL_INSTANCE

/-- Causal order: derived from the frozen cone (`causal_le_iff`, `causal_lt_iff`); no extra
causal axiom is used anywhere in Stages I–IX. -/
def causalStatus : DepStatus := DepStatus.DERIVED

/-- **§14.**  None of the three commonly assumed primitive inputs is primitive here. -/
theorem three_candidate_primitives_are_not_primitive :
    dimensionStatus ≠ DepStatus.INHERITED_PRIMITIVE
    ∧ manifoldStatus ≠ DepStatus.INHERITED_PRIMITIVE
    ∧ causalStatus ≠ DepStatus.INHERITED_PRIMITIVE := by decide

/-! ### Statuses recorded for the downstream objects -/

/-- Exterior derivative on the affine carrier: canonical instance of the mathlib operator. -/
def exteriorDerivStatus : DepStatus := DepStatus.CANONICAL_INSTANCE

/-- Pointwise Hodge operator on 2-forms: canonically constructed by musical transport of the
frozen algebraic `⋆` (`starForm`, `starForm_mus`). -/
def pointwiseHodgeStatus : DepStatus := DepStatus.CANONICAL_CONSTRUCTION

/-- `dF = 0` for `F = dA`: derived from `d² = 0`. -/
def firstEquationStatus : DepStatus := DepStatus.DERIVED

/-- `A ↦ A + dχ`: derived from `d² = 0`. -/
def gaugeRedundancyStatus : DepStatus := DepStatus.DERIVED

/-- `d⋆F = 0`: refuted as a consequence of the previous items by an explicit counterexample
(`second_equation_independent`). -/
def secondEquationStatus : DepStatus := DepStatus.NEW_INPUT_REQUIRED

/-- The quadratic density/action: at least a two-parameter family is available
(`quadratic_density_not_unique`), so no functional is singled out. -/
def actionStatus : DepStatus := DepStatus.NEW_INPUT_REQUIRED

/-- A spinor module: a Clifford action exists but is exhibited through the frozen matrix
comparison model (`weylAction`). -/
def spinorModuleStatus : DepStatus := DepStatus.COMPARISON_ASSISTED

/-- A mass parameter: no scale exists in the frozen data (`dirac_mass_rescales`). -/
def massStatus : DepStatus := DepStatus.NEW_INPUT_REQUIRED

/-- A coupling coefficient: its value is absorbable (`coupling_absorb`), so only its
vanishing/non-vanishing is meaningful and even that is not determined upstream. -/
def couplingStatus : DepStatus := DepStatus.NEW_INPUT_REQUIRED

/-- A positive-frequency complex structure on a solution space: not determined by the derived
`J`'s (`conj_sq_neg_one`, `two_complex_structures_on_plane`, `hodgeStar_ne_neg`). -/
def positiveFrequencyStatus : DepStatus := DepStatus.NEW_INPUT_REQUIRED

/-- The Poincaré lemma for differential forms: true mathematics, absent from the library and
not formalized here.  This is explicitly *not* a new-input item. -/
def poincareLemmaStatus : DepStatus := DepStatus.NOT_YET_FORMALIZED

/-- Little-group/helicity representation theory on the transverse plane. -/
def helicityStatus : DepStatus := DepStatus.NOT_YET_FORMALIZED

/-- **The classification is not vacuous:** the frontier separates genuinely underdetermined
objects from merely unformalized ones. -/
theorem frontier_is_nontrivial :
    secondEquationStatus = DepStatus.NEW_INPUT_REQUIRED
    ∧ poincareLemmaStatus = DepStatus.NOT_YET_FORMALIZED
    ∧ secondEquationStatus ≠ poincareLemmaStatus := by decide

/-! ## The closed Task-15 results, in one statement -/

/-- **Task 15, the structures that propagate from the frozen baseline with no new input.**

1. the carrier is `1 + 3` dimensional;
2. it is canonically a smooth manifold;
3. its causal order is the frozen cone order;
4. `d² = 0` for smooth forms on it;
5. the pointwise Hodge operator on 2-forms intertwines the frozen algebraic `⋆`;
6. it squares to `-1`;
7. the transverse quotient of a future null direction is two-dimensional. -/
theorem task15_no_new_input :
    Module.finrank ℝ Spin = 1 + Module.finrank ℝ (Fin 3 → ℝ)
    ∧ IsManifold 𝓘(ℝ, Spin) ⊤ Spin
    ∧ (∀ x y : Spin, CLe x y ↔ y - x ∈ ConeS)
    ∧ (∀ (k : ℕ) (f : Form k), IsSmoothForm f →
        _root_.extDeriv (_root_.extDeriv f) = 0)
    ∧ (∀ z : ⋀[ℝ]^2 Spin, starForm (mus z) = mus (hodgeStar z))
    ∧ (∀ psi : Spin [⋀^Fin 2]→L[ℝ] ℝ, starForm (starForm psi) = -psi)
    ∧ (∀ k : Spin, k ∈ NullFuture → Module.finrank ℝ (transverse k) = 2) :=
  ⟨finrank_carrier_split, carrier_isManifold, causal_le_iff,
    fun _ _ h => dd_eq_zero h, starForm_mus, starForm_starForm,
    fun _ hk => finrank_transverse hk⟩

/-- **Task 15, the proved obstructions.**  Each conjunct is a negative result: it shows that
the named object is *not* determined by the frozen baseline.

1. there is an exact (hence closed) smooth 2-form with `d⋆F ≠ 0`, so the second Maxwell-type
   equation is additional input;
2. the two quadratic densities available from the frozen data are linearly independent, so no
   quadratic action functional is singled out;
3. a position-dependent phase rotation destroys closedness, so localizing the phase requires
   a comparison device that the flat structure does not supply;
4. the two orientations already give two *distinct* complex structures on `Λ²𝒮`, so a
   `J² = -1` operator is not a canonical datum. -/
theorem task15_obstructions :
    (∃ (F : Form 2) (A : Form 1), IsSmoothForm F ∧ IsSmoothForm A ∧
        F = _root_.extDeriv A ∧ _root_.extDeriv F = 0 ∧
        _root_.extDeriv (fun x => starForm (F x)) ≠ 0)
    ∧ (∀ a b : ℝ, (∀ z : ⋀[ℝ]^2 Spin, a * dens1 z + b * dens2 z = 0) → a = 0 ∧ b = 0)
    ∧ (∃ (th : Spin → ℝ) (F : Form 2), ContDiff ℝ ∞ th ∧ IsSmoothForm F ∧
        _root_.extDeriv F = 0 ∧
        _root_.extDeriv (fun x => phaseRotForm (th x) (F x)) ≠ 0)
    ∧ (hodgeStar : (⋀[ℝ]^2 Spin) →ₗ[ℝ] _) ≠ -hodgeStar :=
  ⟨second_equation_independent, quadratic_density_not_unique, local_phase_needs_comparison,
    hodgeStar_ne_neg⟩

/-- **The mass obstruction, packaged for the constructed Clifford module.**  Every solution
of `Dψ = m·ψ` is carried by a dilation to a solution with mass `l·m`; since the frozen data
are dilation covariant (`dilation_changes_norm` shows only the *normalization* of `B`
changes, and `B` is fixed only up to scale by the kinematics), no value of `m` is singled
out. -/
theorem task15_mass_has_no_provenance {psi : Spin → WeylS} (hpsi : Differentiable ℝ psi)
    (m : ℝ) (h : ∀ x, diracOp weylAction psi x = m • psi x) (l : ℝ) (x : Spin) :
    diracOp weylAction (fun y => psi (l • y)) x = (l * m) • (fun y => psi (l • y)) x :=
  dirac_mass_rescales weylAction hpsi m h l x

end Task15

/-! ## Axiom audit for the central Task-15 theorems -/

-- Stage 0 : the three candidate primitives
#print axioms Task15.finrank_carrier_split
#print axioms Task15.carrier_isManifold
#print axioms Task15.tangentBundle_trivial
#print axioms Task15.causal_le_iff
#print axioms Task15.causal_lt_iff
#print axioms Task15.dilation_changes_norm

-- Stage I : differential structure
#print axioms Task15.dd_eq_zero
#print axioms Task15.extDeriv_potential
#print axioms Task15.gauge_redundancy

-- Stage II : the pointwise Hodge operator
#print axioms Task15.musEquiv
#print axioms Task15.starForm_mus
#print axioms Task15.starForm_starForm
#print axioms Task15.starForm_opposite_orientation

-- Stage III : the Maxwell-type audit
#print axioms Task15.dF_zero_of_exact
#print axioms Task15.second_equation_independent

-- Stage IV : the quadratic density
#print axioms Task15.pairB_GLor_wedge
#print axioms Task15.quadratic_density_not_unique

-- Stage V : phase
#print axioms Task15.phaseRot_add
#print axioms Task15.phaseRot_opposite_orientation
#print axioms Task15.local_phase_needs_comparison

-- Stages VI–VII : spinorial branch
#print axioms Task15.weylAction
#print axioms Task15.weyl_chirality
#print axioms Task15.dirac_dilation
#print axioms Task15.dirac_mass_rescales

-- Stage VIII : coupling
#print axioms Task15.coupling_absorb

-- Stage IX : null/transverse branch
#print axioms Task15.nullFuture_GLor
#print axioms Task15.finrank_perp
#print axioms Task15.finrank_transverse

-- Stage X : the quantization boundary
#print axioms Task15.conj_sq_neg_one
#print axioms Task15.two_complex_structures_on_plane
#print axioms Task15.hodgeStar_ne_neg

-- Packaged endpoints
#print axioms Task15.task15_no_new_input
#print axioms Task15.task15_obstructions
#print axioms Task15.task15_mass_has_no_provenance
#print axioms Task15.three_candidate_primitives_are_not_primitive
#print axioms Task15.not_formalized_ne_new_input
#print axioms Task15.frontier_is_nontrivial
