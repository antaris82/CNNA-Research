import Kinematics.CompatibilityImports
import Kinematics.Task16Mass
import Kinematics.Task16Phase
import Kinematics.Task16PositiveFrequency
import Kinematics.Task15Final

/-!
# Task 16 : the hardened frontier, packaged

This module fixes the Task-16 classification vocabularies, records the verdict reached for
each of the three audited topics, states formally in which cases the Task-15 record is
superseded, and prints the axiom dependencies of every Task-16 endpoint.

The Task-15 modules are left untouched: `Task15.massStatus` and
`Task15.positiveFrequencyStatus` still record what Task 15 concluded.  The theorems
`mass_classification_downgraded` and `positive_frequency_classification_downgraded` state
formally that Task 16 no longer asserts those classifications.

The prose audit is `REPORT_TASK16_FRONTIER_HARDENING.md`; the Lean source is authoritative.
-/

noncomputable section

namespace Task16

open Task9 Task10 Task15

/-! ## The Task-16 vocabularies -/

/-- The four-way distinction that Task 16 must respect.  `NEW_INPUT_REQUIRED` is reserved
for objects for which an actual non-derivability, non-uniqueness or obstruction theorem has
been proved; a mere failure to find a construction is `NOT_YET_DERIVED`, and a mere library
gap is `NOT_YET_FORMALIZED`. -/
inductive DepClass
  /-- No derivation is known, and no obstruction has been proved. -/
  | NOT_YET_DERIVED
  /-- Mathematically available, not formalized here. -/
  | NOT_YET_FORMALIZED
  /-- Available, but not singled out: a proved non-uniqueness. -/
  | NONCANONICAL
  /-- Proved not to be determined by the existing data. -/
  | NEW_INPUT_REQUIRED
  deriving DecidableEq, Repr

theorem depClass_all_distinct :
    DepClass.NOT_YET_DERIVED ≠ DepClass.NOT_YET_FORMALIZED
    ∧ DepClass.NOT_YET_FORMALIZED ≠ DepClass.NONCANONICAL
    ∧ DepClass.NONCANONICAL ≠ DepClass.NEW_INPUT_REQUIRED
    ∧ DepClass.NOT_YET_DERIVED ≠ DepClass.NEW_INPUT_REQUIRED := by decide

/-- The verdict vocabulary imposed for Part A. -/
inductive MassVerdict
  | MASS_DERIVED
  | MASS_CANONICALLY_AVAILABLE
  | MASS_NONCANONICAL
  | MASS_NEW_INPUT_REQUIRED
  | MASS_NOT_YET_FORMALIZED
  | MASS_OPEN
  deriving DecidableEq, Repr

/-- The verdict vocabulary imposed for Part B. -/
inductive PhaseVerdict
  | ORDINARY_D_SUFFICIENT
  | ORDINARY_D_INSUFFICIENT
  | ADDITIONAL_LOCAL_COMPARISON_REQUIRED
  | CONNECTION_CANONICALLY_FORCED
  | CONNECTION_NONUNIQUE
  | CONNECTION_NOT_YET_FORMALIZED
  | CONNECTION_OPEN
  deriving DecidableEq, Repr

/-- The verdict vocabulary imposed for Part C. -/
inductive FrequencyVerdict
  | POSITIVE_FREQUENCY_CANONICAL
  | POSITIVE_FREQUENCY_NONCANONICAL
  | POSITIVE_FREQUENCY_NEW_INPUT_REQUIRED
  | POSITIVE_FREQUENCY_NOT_YET_FORMALIZED
  | POSITIVE_FREQUENCY_PREMATURE
  | POSITIVE_FREQUENCY_OPEN
  deriving DecidableEq, Repr

/-! ## The verdicts -/

/-- **Part A verdict.**  A nonzero automorphism-invariant scalar exists in the frozen data
(`frozen_data_determine_a_nonzero_invariant_scalar`), the dilations of the Task-15 argument
are not automorphisms of that data (`dilation_jordan_iff`, `dilation_not_mem_GLorWide`), and
every real value is realized in the mass slot (`mass_solution_exists`).  Available but not
singled out. -/
def massVerdict : MassVerdict := MassVerdict.MASS_NONCANONICAL

/-- The Task-A entry in the four-way vocabulary. -/
def massClass : DepClass := DepClass.NONCANONICAL

/-- **Part B verdict, first component.**  Preserved from Task 15
(`Task15.local_phase_needs_comparison`). -/
def ordinaryDVerdict : PhaseVerdict := PhaseVerdict.ORDINARY_D_INSUFFICIENT

/-- **Part B verdict, second component.**  Proved in Task 16
(`no_fixed_comparison_data_is_locally_covariant`): no comparison datum held fixed can make
the corrected derivative locally phase covariant. -/
def comparisonVerdict : PhaseVerdict := PhaseVerdict.ADDITIONAL_LOCAL_COMPARISON_REQUIRED

/-- **Part B verdict, third component.**  `gauge_restores_covariance` holds for *every*
datum and `compensator_not_unique` exhibits inequivalent, non-phase-valued solutions of the
same covariance requirement; so connection data are not forced to be unique or phase-valued
by covariance alone. -/
def connectionVerdict : PhaseVerdict := PhaseVerdict.CONNECTION_NONUNIQUE

/-- **Part C verdict.**  The `J² = -1` nonuniqueness stands
(`sq_neg_one_underdetermined_on_bivectors`), but a positive-frequency decomposition has no
carrier: only a linear solution space (`solSpace`) and a translation action
(`translate_mem_solSpace`) exist; no energy/frequency notion and no invariant
bilinear/symplectic pairing do. -/
def frequencyVerdict : FrequencyVerdict := FrequencyVerdict.POSITIVE_FREQUENCY_PREMATURE

/-- The Part-C entry in the four-way vocabulary: the missing items are missing formalization
(indeed missing construction), not proved obstructions. -/
def frequencyClass : DepClass := DepClass.NOT_YET_FORMALIZED

/-! ## Formal record of the two downgrades -/

/-- **Downgrade A.**  Task 15 classified the mass parameter as new input; Task 16 does not,
and the two classifications are different. -/
theorem mass_classification_downgraded :
    Task15.massStatus = Task15.DepStatus.NEW_INPUT_REQUIRED
    ∧ massVerdict ≠ MassVerdict.MASS_NEW_INPUT_REQUIRED
    ∧ massClass ≠ DepClass.NEW_INPUT_REQUIRED := by decide

/-- **Downgrade C.**  Task 15 classified the positive-frequency structure as new input;
Task 16 records it as premature, which is a different classification and in particular is
not an obstruction claim. -/
theorem positive_frequency_classification_downgraded :
    Task15.positiveFrequencyStatus = Task15.DepStatus.NEW_INPUT_REQUIRED
    ∧ frequencyVerdict ≠ FrequencyVerdict.POSITIVE_FREQUENCY_NEW_INPUT_REQUIRED
    ∧ frequencyClass ≠ DepClass.NEW_INPUT_REQUIRED := by decide

/-- **No collapse of the Part-B categories.**  Insufficiency of `d`, the necessity of extra
comparison data, and the status of a connection are three different verdicts. -/
theorem phase_verdicts_distinct :
    ordinaryDVerdict ≠ comparisonVerdict
    ∧ comparisonVerdict ≠ connectionVerdict
    ∧ connectionVerdict ≠ PhaseVerdict.CONNECTION_CANONICALLY_FORCED := by decide

/-! ## The packaged Task-16 endpoint -/

/-- **Task 16, frontier hardening.**  The three mathematical statements on which the
hardened classifications rest:

1. **Mass.**  The frozen data determine a nonzero automorphism-invariant scalar; the
   dilations used by Task 15 are not automorphisms of the frozen algebra; every real value
   is realized in the mass slot of a nonvanishing solution.
2. **Local phase.**  No fixed comparison datum is locally phase covariant, while every datum
   admits a transform restoring covariance and inequivalent non-phase-valued data do so too.
3. **Positive frequency.**  `J² = -1` is underdetermined on the frozen bivector space; a
   linear solution space with a time-translation action exists; nothing more. -/
theorem task16_frontier_hardening :
    ((∃ m : ℝ, m ≠ 0 ∧ (∀ F ∈ GLor, NS (F sOne) = m)
        ∧ (∀ f : Spin ≃ₗ[ℝ] Spin, IsJordanAut f → NS (f sOne) = m))
      ∧ (∀ l : ℝ, (∀ x y : Spin, l • sJ x y = sJ (l • x) (l • y)) → l = 0 ∨ l = 1)
      ∧ (∀ m : ℝ, ∃ psi : Spin → WeylS, Differentiable ℝ psi ∧ (∀ x, psi x ≠ 0) ∧
          ∀ x, diracOp weylAction psi x = m • psi x))
    ∧ ((∀ Lam : Spin → Spin → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
          ∃ (th : Spin → ℝ) (psi : Spin → (ℝ × ℝ)) (x u : Spin),
            ContDiff ℝ ⊤ th ∧ ContDiff ℝ ⊤ psi ∧
            covDeriv Lam (fun y => phaseOp J0 (th y) (psi y)) x u
              ≠ phaseOp J0 (th x) (covDeriv Lam psi x u))
      ∧ (∃ Lam1 Lam2 : Spin → Spin → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
          Lam1 ≠ Lam2
          ∧ (∀ a : ℝ, Lam2 0 sOne ≠ a • J0)
          ∧ (∀ (th : Spin → ℝ) (psi : Spin → (ℝ × ℝ)) (x u : Spin), DifferentiableAt ℝ th x →
              DifferentiableAt ℝ psi x →
              covDeriv (gaugeT J0 th Lam1) (fun y => phaseOp J0 (th y) (psi y)) x u
                = phaseOp J0 (th x) (covDeriv Lam1 psi x u))
          ∧ (∀ (th : Spin → ℝ) (psi : Spin → (ℝ × ℝ)) (x u : Spin), DifferentiableAt ℝ th x →
              DifferentiableAt ℝ psi x →
              covDeriv (gaugeT J0 th Lam2) (fun y => phaseOp J0 (th y) (psi y)) x u
                = phaseOp J0 (th x) (covDeriv Lam2 psi x u))))
    ∧ ((∃ J K : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin),
          (∀ z, J (J z) = -z) ∧ (∀ z, K (K z) = -z) ∧ J ≠ K)
      ∧ (∀ psi phi : Spin → WeylS, psi ∈ solSpace weylAction → phi ∈ solSpace weylAction →
          psi + phi ∈ solSpace weylAction)
      ∧ (∀ (psi : Spin → WeylS) (s : ℝ), psi ∈ solSpace weylAction →
          (fun y => psi (y + s • sOne)) ∈ solSpace weylAction)) :=
  ⟨task16_mass_statement, task16_phase_statement,
    task16_positive_frequency_statement weylAction⟩

end Task16

/-! ## Axiom audit for the Task-16 endpoints -/

-- Part A : mass
#print axioms Task16.jordanAut_fixes_unit
#print axioms Task16.dilation_jordan_iff
#print axioms Task16.dilation_not_mem_GLorWide
#print axioms Task16.frozen_data_determine_a_nonzero_invariant_scalar
#print axioms Task16.diracOp_expProfile
#print axioms Task16.mass_solution_exists
#print axioms Task16.task16_mass_statement

-- Part B : local phase
#print axioms Task16.fderiv_local_phase
#print axioms Task16.no_fixed_comparison_data_is_locally_covariant
#print axioms Task16.gauge_restores_covariance
#print axioms Task16.id_not_smul_J
#print axioms Task16.compensator_not_unique
#print axioms Task16.task16_phase_statement

-- Part C : positive frequency prerequisites
#print axioms Task16.sq_neg_one_underdetermined_on_bivectors
#print axioms Task16.solSpace
#print axioms Task16.translate_mem_solSpace
#print axioms Task16.task16_positive_frequency_statement

-- Classification records
#print axioms Task16.depClass_all_distinct
#print axioms Task16.mass_classification_downgraded
#print axioms Task16.positive_frequency_classification_downgraded
#print axioms Task16.phase_verdicts_distinct
#print axioms Task16.task16_frontier_hardening
