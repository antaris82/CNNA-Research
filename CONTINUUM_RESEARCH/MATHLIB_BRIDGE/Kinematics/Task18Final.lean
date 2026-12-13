import Kinematics.CompatibilityImports
import Kinematics.Task18FieldBridge

/-!
# Task 18 : packaged verdicts, endpoint theorem and axiom audit

This module fixes the Task-18 classification vocabularies, records the verdict reached for
each arrow of the dependency graph, packages the endpoint on the concrete witness
`J = Task16.J0` (the standard complex structure of the plane), and prints the axiom
dependencies of every Task-18 endpoint.

The arrows are deliberately kept **separate**:

```
local phase covariance
    ↓                                        (Task 16, not reproved here)
transforming comparison data
    ↓  + direction linearity  ← additional input, `covariance_does_not_force_direction_linearity`
connection structure                          `dirLinear_iff_isKoszulConn`
    ↓  + J-compatibility
J-compatible connection                       `covDeriv_J_compat_iff`
    ⇏                                         `J_compat_does_not_force_phase_valued`
phase-valued connection Γ = a J               restricted subbranch
    ↓                                         `gaugeT_phaseConn`
a ↦ a - dθ
    ↓                                         `curv`, `curv_gauge_invariant`
f = da,  f' = f
    ↓                                         `curv_closed`
df = 0
    ↓                                         `task18_curvature_eq_task15_exact_sector`
exact Task-15 F sector (not all F)            `exact_sector_is_proper`
```

The prose audit is `REPORT_TASK18_CONNECTION_CURVATURE.md`; the Lean source is
authoritative.
-/

noncomputable section

namespace Task18

open Task9 Task10 Task15 Task16
open scoped ContDiff

/-! ## Vocabularies -/

/-- Verdict vocabulary for the connection question (Part B). -/
inductive ConnVerdict
  /-- Direction linearity alone yields all remaining connection axioms. -/
  | CONNECTION_AXIOMS_DERIVED_FROM_DIRECTION_LINEARITY
  /-- The connection class is the restricted compensator class, but the axioms need more. -/
  | CONNECTION_EQUIVALENT_TO_RESTRICTED_COMPENSATOR
  /-- A further axiom beyond direction linearity had to be imposed. -/
  | ADDITIONAL_CONNECTION_AXIOM_REQUIRED
  /-- Not formalized. -/
  | CONNECTION_NOT_YET_FORMALIZED
  /-- The forbidden verdict: local phase covariance by itself proves the connection axioms. -/
  | LOCAL_PHASE_FORCES_A_CONNECTION
  deriving DecidableEq, Repr

/-- Verdict vocabulary for the `J`-compatibility falsification test (Part F). -/
inductive JCompatVerdict
  | J_COMPATIBILITY_DOES_NOT_FORCE_PHASE_VALUED_CONNECTION
  | J_COMPATIBILITY_FORCES_PHASE_VALUED_CONNECTION
  | J_COMPATIBILITY_NOT_YET_FORMALIZED
  deriving DecidableEq, Repr

/-- Verdict vocabulary for the phase-valued branch (Part G). -/
inductive PhaseBranchVerdict
  | PHASE_VALUED_CONNECTION_REQUIRES_RESTRICTION
  | PHASE_VALUED_CONNECTION_DERIVED
  | PHASE_VALUED_CONNECTION_NOT_YET_FORMALIZED
  deriving DecidableEq, Repr

/-- Verdict vocabulary for the curvature-sector comparison (Part J). -/
inductive CurvSectorVerdict
  | TASK18_CURVATURE_EQ_TASK15_EXACT_F_SECTOR
  | TASK18_CURVATURE_EQ_ALL_TASK15_F
  | TASK18_CURVATURE_STRICTLY_SMALLER_THAN_EXACT_SECTOR
  | TASK18_CURVATURE_NOT_YET_FORMALIZED
  deriving DecidableEq, Repr

/-- Verdict vocabulary for the comparison of the two potential transformations (Part K). -/
inductive GaugeRelVerdict
  | SAME_EQUIVALENCE_RELATION_UP_TO_SIGN
  | CANONICALLY_REPARAMETRIZED
  | LINKED_BUT_DISTINCT
  | UNRESOLVED
  deriving DecidableEq, Repr

/-- Verdict vocabulary for the Hodge-phase comparison (Part L). -/
inductive HodgePhaseVerdict
  | HODGE_PHASE_IS_INSTANCE_OF_GENERIC_J_PHASE
  | CANONICALLY_INTERTWINED
  | HODGE_PHASE_NOT_YET_FORMALIZED
  deriving DecidableEq, Repr

/-- Status of items which were not formalized in Task 18 (Parts C and 12). -/
inductive Task18Status
  | PROVED
  | NOT_YET_FORMALIZED
  | OPEN
  deriving DecidableEq, Repr

/-! ## Recorded verdicts -/

/-- Part B.  Direction linearity is the *only* additional requirement: given it, the Leibniz
rule and additivity are automatic (`covDeriv_isKoszulConn`), and conversely the Koszul axioms
return direction linearity (`dirLinear_iff_isKoszulConn`). -/
def connVerdict : ConnVerdict :=
  ConnVerdict.CONNECTION_AXIOMS_DERIVED_FROM_DIRECTION_LINEARITY

/-- The forbidden verdict is *not* the one recorded: local phase covariance alone does not
prove the connection axioms (`covariance_does_not_force_direction_linearity`). -/
theorem connVerdict_not_local_phase_forces :
    connVerdict ≠ ConnVerdict.LOCAL_PHASE_FORCES_A_CONNECTION := by decide

/-- Part F. -/
def jCompatVerdict : JCompatVerdict :=
  JCompatVerdict.J_COMPATIBILITY_DOES_NOT_FORCE_PHASE_VALUED_CONNECTION

theorem jCompatVerdict_not_forcing :
    jCompatVerdict ≠ JCompatVerdict.J_COMPATIBILITY_FORCES_PHASE_VALUED_CONNECTION := by decide

/-- Part G. -/
def phaseBranchVerdict : PhaseBranchVerdict :=
  PhaseBranchVerdict.PHASE_VALUED_CONNECTION_REQUIRES_RESTRICTION

/-- Part J. -/
def curvSectorVerdict : CurvSectorVerdict :=
  CurvSectorVerdict.TASK18_CURVATURE_EQ_TASK15_EXACT_F_SECTOR

theorem curvSectorVerdict_not_all_F :
    curvSectorVerdict ≠ CurvSectorVerdict.TASK18_CURVATURE_EQ_ALL_TASK15_F := by decide

/-- Part K.  The relations are literally the same, the reparameterization being `χ = -θ`. -/
def gaugeRelVerdict : GaugeRelVerdict :=
  GaugeRelVerdict.SAME_EQUIVALENCE_RELATION_UP_TO_SIGN

/-- Part L, for the 2-form sector only. -/
def hodgePhaseVerdict : HodgePhaseVerdict :=
  HodgePhaseVerdict.HODGE_PHASE_IS_INSTANCE_OF_GENERIC_J_PHASE

/-- Part C: the comparison with a mathlib bundle-connection API was not carried out; the
intrinsic flat-trivial-bundle construction (`IsKoszulConn`) stands on its own. -/
def mathlibComparisonStatus : Task18Status := Task18Status.NOT_YET_FORMALIZED

/-- Section 12: the general `End(M)`-valued curvature `Ω = dΓ + Γ ∧ Γ` was not formalized; it
is explicitly optional and does not gate the Task-18 dependency question. -/
def generalCurvatureStatus : Task18Status := Task18Status.NOT_YET_FORMALIZED

/-- The relation between the Hodge phase on 2-forms and the phase acting on the spinor module
remains open: no intertwiner is constructed. -/
def spinorHodgeIntertwinerStatus : Task18Status := Task18Status.OPEN

theorem statuses_distinct :
    Task18Status.PROVED ≠ Task18Status.NOT_YET_FORMALIZED
      ∧ Task18Status.NOT_YET_FORMALIZED ≠ Task18Status.OPEN := by decide

/-! ## The packaged endpoint, on the concrete witness `J0` -/

theorem plane_ne_zero : ((1 : ℝ), (0 : ℝ)) ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp at this

/-- **Task 18, packaged.**  On the plane with its standard complex structure `J0`:

1. direction linearity of the compensator is *equivalent* to direction linearity of the
   Task-16 compensated derivative (Part A);
2. direction linearity is *equivalent* to the Koszul connection axioms, so the Leibniz rule
   costs nothing extra (Part B);
3. direction linearity is nevertheless a genuinely additional input: a compensator satisfying
   the Task-16 covariance requirement need not be direction linear;
4. the Task-16 gauge transform preserves the connection class (Part D);
5. `J`-compatibility is exactly the commutation `Γ J = J Γ`, and it does **not** force
   `Γ = a J` (Part F);
6. inside the restricted phase-valued branch the 1-form transforms as `a ↦ a - dθ` (Part H);
7. the curvature `f = da` is invariant under that transformation and closed (Part I);
8. the Task-18 curvature sector is exactly the exact Task-15 `F` sector, which is a proper
   subclass of all smooth Task-15 2-forms (Part J);
9. the Task-15 and Task-18 potential redundancies are the same relation (Part K);
10. the Task-15 Hodge phase is the generic Task-16 `J`-phase at `J = starFormL` (Part L). -/
theorem task18_connection_curvature :
    (∀ (Lam : Spin → Spin → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (x : Spin),
        DirLinearAt Lam x ↔ ∀ psi : Spin → (ℝ × ℝ), ContDiff ℝ ∞ psi →
          IsLinearMap ℝ (fun u => covDeriv Lam psi x u))
    ∧ (∀ Lam : Spin → Spin → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        DirLinear Lam ↔ IsKoszulConn (covDeriv Lam))
    ∧ (∃ Lam : Spin → Spin → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        (∀ (th : Spin → ℝ) (psi : Spin → (ℝ × ℝ)) (x u : Spin), DifferentiableAt ℝ th x →
            DifferentiableAt ℝ psi x →
            covDeriv (gaugeT J0 th Lam) (fun y => phaseOp J0 (th y) (psi y)) x u
              = phaseOp J0 (th x) (covDeriv Lam psi x u))
          ∧ ¬ DirLinear Lam)
    ∧ (∀ (th : Spin → ℝ) (Lam : Spin → Spin → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))),
        DirLinear Lam → DirLinear (gaugeT J0 th Lam))
    ∧ (∀ Lam : Spin → Spin → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        (∀ psi : Spin → (ℝ × ℝ), ContDiff ℝ ∞ psi → ∀ x u,
            covDeriv Lam (fun y => J0 (psi y)) x u = J0 (covDeriv Lam psi x u))
          ↔ JCompat J0 Lam)
    ∧ (∃ Lam : Spin → Spin → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        DirLinear Lam ∧ JCompat J0 Lam ∧ ∃ x u : Spin, ∀ a : ℝ, Lam x u ≠ a • J0)
    ∧ (∀ (th : Spin → ℝ) (a : Spin → Spin →L[ℝ] ℝ),
        gaugeT J0 th (phaseConn J0 a) = phaseConn J0 (fun x => a x - fderiv ℝ th x))
    ∧ (∀ (A : Form 1), IsSmoothForm A → ∀ th : Spin → ℝ, ContDiff ℝ ∞ th →
        curv (fun x => A x - dScal th x) = curv A ∧ _root_.extDeriv (curv A) = 0)
    ∧ (∀ F : Form 2, IsPhaseConnCurvature J0 F ↔ IsExactF F)
    ∧ (∃ F : Form 2, IsSmoothForm F ∧ ¬ IsExactF F)
    ∧ (∀ A B : Form 1, GaugeRel18 A B ↔ GaugeRel15 A B)
    ∧ (∀ (t : ℝ) (psi : Spin [⋀^Fin 2]→L[ℝ] ℝ), phaseOp starFormL t psi = phaseRotForm t psi) := by
  refine ⟨fun _ _ => dirLinearAt_iff, fun _ => dirLinear_iff_isKoszulConn,
    covariance_does_not_force_direction_linearity J0_sq plane_ne_zero,
    fun th _ h => dirLinear_gaugeT J0 th h, fun _ => covDeriv_J_compat_iff, ?_,
    fun th a => gaugeT_phaseConn J0_sq th a,
    fun A hA th hth => ⟨curv_gauge_invariant hA hth, curv_closed hA⟩,
    fun F => task18_curvature_eq_task15_exact_sector J0 F, exact_sector_is_proper,
    gaugeRel18_iff_gaugeRel15, hodge_phase_is_instance_of_generic_J_phase⟩
  obtain ⟨Lam, h1, h2, _, h4⟩ := J_compat_does_not_force_phase_valued J0_sq plane_ne_zero
  exact ⟨Lam, h1, h2, h4⟩

/-! ## Axiom audit -/

#print axioms dirLinearAt_iff
#print axioms dirLinear_iff_isKoszulConn
#print axioms covDeriv_leibniz
#print axioms covariance_does_not_force_direction_linearity
#print axioms dirLinear_gaugeT
#print axioms gaugeT_contDiff
#print axioms gaugeT_eq_conj_sub_dg
#print axioms fderiv_phaseOp_eq
#print axioms covDeriv_J_compat_iff
#print axioms J_compat_does_not_force_phase_valued
#print axioms phase_valued_is_proper_subclass
#print axioms gaugeT_phaseConn
#print axioms gaugeT_connOfForm
#print axioms curv_gauge_invariant
#print axioms curv_closed
#print axioms task18_abelian_curvature
#print axioms task18_curvature_eq_task15_exact_sector
#print axioms exact_sector_is_proper
#print axioms gaugeRel18_iff_gaugeRel15
#print axioms hodge_phase_is_instance_of_generic_J_phase
#print axioms task18_connection_curvature
#print axioms connVerdict_not_local_phase_forces
#print axioms jCompatVerdict_not_forcing
#print axioms curvSectorVerdict_not_all_F
#print axioms statuses_distinct

end Task18
