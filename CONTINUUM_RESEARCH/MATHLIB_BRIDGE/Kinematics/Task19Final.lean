import Kinematics.CompatibilityImports
import Kinematics.Task19Reduction

/-!
# Task 19 : packaged verdicts, decision tree and axiom audit

Task 19 asks one question:

```
Does the structure already present after Task 18 reduce the admissible J-compatible
connection coefficients from Cent(J) to the one-dimensional algebra ℝ·J ?
```

The answer proved here, on the carrier the project actually supplies (the Task-15 2-form
sector, `J = starFormL`), is **NO**.

```
                    J-compatible connection
                             │                        `covDeriv_J_compat_iff`  (Task 18)
                             ↓
                      Γ ∈ Cent(J)
                             │                        `metricCompat_iff_skew`  (Part 3)
              + available pairing compatibility
                             ↓
                  Γ ∈ Cent(J) ∩ Skew(h)
                             │
        h = gForm (canonical, B-induced) : STRICTLY LARGER than ℝ·J,
                                           and meets ℝ·J only in 0
        h = eForm (frame Euclidean)      : STRICTLY LARGER than ℝ·J
                             ↓
                  additional reduction needed
```

Recorded facts (all proved):

* `finrank_TwoForm : finrank ℝ TwoForm = 6` — the carrier is three complex dimensional, so
  the two-real-dimensional classification `cent_skew_eq_phase_of_finrank_two` does **not**
  apply to it;
* the canonical pairing `gForm` exists, is symmetric and nondegenerate, and `starFormL` is
  `gForm`-*self-adjoint*, hence `ℝ·J ∩ Skew(gForm) = 0`;
* `witnessOp` is a nonzero element of `Cent(starFormL) ∩ Skew(gForm) ∩ Skew(eForm)` lying
  outside `spanℝ{I, J}`;
* consequently `metric_and_J_compat_does_not_force_phase_valued`.

Since `Γ = aJ` is *not* forced, the Task-18 curvature consequences (`a ↦ a - dθ`, `f = da`,
gauge invariance, `df = 0`) remain **conditional** on the phase-valued restriction; they are
not reproved here.
-/

noncomputable section

namespace Task19

open Task9 Task10 Task15 Task16 Task18
open Module
open scoped ContDiff

/-! ## Vocabularies -/

/-- Verdict vocabulary for the centralizer question (Task-19 §5). -/
inductive CentVerdict
  /-- `Cent(J) = spanℝ{I, J}`. -/
  | CENTRALIZER_TWO_DIMENSIONAL
  /-- `Cent(J)` strictly contains the phase algebra. -/
  | CENTRALIZER_LARGER_THAN_PHASE_ALGEBRA
  /-- Not classified. -/
  | CENTRALIZER_NOT_YET_CLASSIFIED
  deriving DecidableEq, Repr

/-- Verdict vocabulary for the intersection question (Task-19 §7). -/
inductive IntersectionVerdict
  /-- `Cent(J) ∩ Skew(h) = ℝ·J`. -/
  | EXACTLY_RJ
  /-- `Cent(J) ∩ Skew(h) ⊋ ℝ·J`. -/
  | STRICTLY_LARGER_THAN_RJ
  /-- The intersection is trivial. -/
  | ZERO
  /-- Depends on further representation data. -/
  | DEPENDS_ON_ADDITIONAL_REPRESENTATION_DATA
  /-- Not formalized. -/
  | NOT_YET_FORMALIZED
  deriving DecidableEq, Repr

/-- Verdict vocabulary for the canonical-subspace question (Task-19 §10). -/
inductive SelectionVerdict
  /-- A canonical complex line is derived. -/
  | CANONICAL_COMPLEX_LINE_DERIVED
  /-- A canonical `J`-invariant real 2-plane is derived. -/
  | CANONICAL_J_INVARIANT_PLANE_DERIVED
  /-- Only available after a comparison choice. -/
  | ONLY_COMPARISON_ASSISTED
  /-- Several such subspaces exist with nothing to choose between them. -/
  | NONUNIQUE
  /-- No such selection exists. -/
  | NO_SUCH_SELECTION
  /-- Not formalized. -/
  | NOT_YET_FORMALIZED
  deriving DecidableEq, Repr

/-- Verdict vocabulary for the Task-19 completion criterion (§22). -/
inductive ReductionVerdict
  /-- The phase-valued connection is derived from existing structure. -/
  | YES_PHASE_VALUED_CONNECTION_DERIVED
  /-- Existing structure leaves a larger connection algebra. -/
  | NO_EXISTING_STRUCTURE_LEAVES_LARGER_ALGEBRA
  /-- True only after an additional identified hypothesis. -/
  | CONDITIONAL_ON_ADDITIONAL_HYPOTHESIS
  /-- Not formalized. -/
  | NOT_YET_FORMALIZED
  deriving DecidableEq, Repr

/-! ## Recorded verdicts -/

/-- §5: on the actual carrier the centralizer is strictly larger than `spanℝ{I, J}`
(`witnessOp_not_phaseAlg`). -/
def centVerdict : CentVerdict := CentVerdict.CENTRALIZER_LARGER_THAN_PHASE_ALGEBRA

/-- §7, canonical pairing: `Cent(J) ∩ Skew(gForm)` is strictly larger than `ℝ·J`
(`cent_inter_skew_gForm_strictly_larger`); it in fact meets `ℝ·J` only in `0`. -/
def intersectionVerdictCanonical : IntersectionVerdict :=
  IntersectionVerdict.STRICTLY_LARGER_THAN_RJ

/-- §7, frame Euclidean pairing: also strictly larger than `ℝ·J`
(`cent_inter_skew_eForm_strictly_larger`). -/
def intersectionVerdictEuclidean : IntersectionVerdict :=
  IntersectionVerdict.STRICTLY_LARGER_THAN_RJ

/-- §10: the carrier contains many `J`-invariant real 2-planes and the development selects
none of them (`planeA_ne_planeB` below). -/
def selectionVerdict : SelectionVerdict := SelectionVerdict.NONUNIQUE

/-- §22: the completion verdict. -/
def reductionVerdict : ReductionVerdict :=
  ReductionVerdict.NO_EXISTING_STRUCTURE_LEAVES_LARGER_ALGEBRA

theorem centVerdict_not_two_dimensional :
    centVerdict ≠ CentVerdict.CENTRALIZER_TWO_DIMENSIONAL := by
  decide

theorem intersectionVerdictCanonical_not_exactly_RJ :
    intersectionVerdictCanonical ≠ IntersectionVerdict.EXACTLY_RJ := by
  decide

theorem intersectionVerdictEuclidean_not_exactly_RJ :
    intersectionVerdictEuclidean ≠ IntersectionVerdict.EXACTLY_RJ := by
  decide

theorem reductionVerdict_not_yes :
    reductionVerdict ≠ ReductionVerdict.YES_PHASE_VALUED_CONNECTION_DERIVED := by
  decide

/-! ## §10.  No canonical complex line: two `J`-invariant planes, nothing to choose -/

/-- The remaining frame coordinate vectors used below. -/
def e1 : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]

/-- The `i`-th frame coordinate as a linear functional. -/
def coordFun (i : Fin 6) : TwoForm →ₗ[ℝ] ℝ := (LinearMap.proj i).comp frameCoordLin

@[simp] theorem coordFun_frameMap (i : Fin 6) (c : Fin 6 → ℝ) :
    coordFun i (frameMap c) = c i := by
  show (frameCoordLin (frameMap c)) i = c i
  rw [frameCoordLin_apply, frameCoord_frameMap]

/-- A `J`-invariant real 2-plane. -/
def planeA : Submodule ℝ TwoForm := Submodule.span ℝ {frameMap e0, frameMap e5}

/-- A second, different `J`-invariant real 2-plane. -/
def planeB : Submodule ℝ TwoForm := Submodule.span ℝ {frameMap e1, frameMap e4}

theorem starFormL_e5 : starFormL (frameMap e5) = -frameMap e0 := by
  rw [starFormL_frameMap, ← map_neg]
  congr 1
  funext i
  fin_cases i <;> simp [hodgeCoord, e0, e5]

theorem starFormL_e1 : starFormL (frameMap e1) = -frameMap e4 := by
  rw [starFormL_frameMap, ← map_neg]
  congr 1
  funext i
  fin_cases i <;> simp [hodgeCoord, e1, e4]

theorem starFormL_e4 : starFormL (frameMap e4) = frameMap e1 := by
  rw [starFormL_frameMap]
  congr 1
  funext i
  fin_cases i <;> simp [hodgeCoord, e1, e4]

theorem planeA_invariant : ∀ v ∈ planeA, starFormL v ∈ planeA := by
  intro v hv
  obtain ⟨p, q, rfl⟩ := Submodule.mem_span_pair.1 hv
  rw [map_add, map_smul, map_smul, starFormL_e0, starFormL_e5]
  exact Submodule.mem_span_pair.2 ⟨-q, p, by module⟩

theorem planeB_invariant : ∀ v ∈ planeB, starFormL v ∈ planeB := by
  intro v hv
  obtain ⟨p, q, rfl⟩ := Submodule.mem_span_pair.1 hv
  rw [map_add, map_smul, map_smul, starFormL_e1, starFormL_e4]
  exact Submodule.mem_span_pair.2 ⟨q, -p, by module⟩

theorem frameMap_e1_mem_planeB : frameMap e1 ∈ planeB :=
  Submodule.mem_span_pair.2 ⟨1, 0, by simp⟩

theorem frameMap_e1_not_mem_planeA : frameMap e1 ∉ planeA := by
  intro hmem
  have hle : planeA ≤ LinearMap.ker (coordFun 1) := by
    refine Submodule.span_le.2 ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hz with rfl | rfl
    · rw [coordFun_frameMap]; simp [e0]
    · rw [coordFun_frameMap]; simp [e5]
  have h1 := hle hmem
  rw [LinearMap.mem_ker, coordFun_frameMap] at h1
  simp [e1] at h1

/-- **§10 (nonuniqueness).**  The carrier has at least two distinct `J`-invariant real
2-planes; nothing in the development selects one of them.  Hence there is no canonically
derived complex line to which the two-dimensional classification could be applied. -/
theorem planeA_ne_planeB :
    planeA ≠ planeB ∧ (∀ v ∈ planeA, starFormL v ∈ planeA)
      ∧ (∀ v ∈ planeB, starFormL v ∈ planeB) := by
  refine ⟨?_, planeA_invariant, planeB_invariant⟩
  intro h
  exact frameMap_e1_not_mem_planeA (h ▸ frameMap_e1_mem_planeB)

/-! ## §11.  Structure group reduction versus connection selection -/

/-- Even inside the phase-valued branch the real 1-form `a` is *not* selected: for the frame
Euclidean pairing (for which `J` is skew) *every* smooth choice of `a` gives a direction
linear, `J`-compatible, metric-compatible connection. -/
theorem coefficient_one_form_not_selected (a : Spin → Spin →L[ℝ] ℝ) :
    DirLinear (phaseConn starFormL a) ∧ JCompat starFormL (phaseConn starFormL a)
      ∧ (∀ x u : Spin, IsSkewAdj eForm (phaseConn starFormL a x u)) := by
  refine ⟨phaseConn_dirLinear _ _, phaseConn_jCompat _ _, ?_⟩
  intro x u
  exact isSkewAdj_eForm_smul (fun v w => starFormL_skew_eForm v w) _

/-! ## The Task-19 endpoint -/

/-- **Task-19 endpoint theorem.**

On the module the Task-18 phase connection actually acts on:

1. the carrier is real six dimensional (three complex dimensional), so the
   two-real-dimensional classification does not apply;
2. the canonical pairing induced by the frozen Lorentz form is symmetric and nondegenerate;
3. `J = starFormL` is *self-adjoint* for it, so the only phase-valued `Γ` compatible with it
   is `Γ = 0`;
4. `Cent(J) ∩ Skew(gForm)` contains a nonzero element outside `spanℝ{I, J}`;
5. the same is true for the frame Euclidean pairing, for which `J` *is* skew;
6. hence there is a direction-linear, `J`-compatible, metric-compatible connection which is
   not phase valued.

`J`-compatibility together with compatibility with an already available pairing therefore
does **not** force `Γ = a J`. -/
theorem task19_phase_reduction_fails :
    finrank ℝ TwoForm = 6
      ∧ (∀ phi psi : TwoForm, gForm phi psi = gForm psi phi)
      ∧ (∀ psi : TwoForm, (∀ phi : TwoForm, gForm phi psi = 0) → psi = 0)
      ∧ (∀ phi psi : TwoForm, gForm (starFormL phi) psi = gForm phi (starFormL psi))
      ∧ (∀ a : ℝ, IsSkewAdj gForm (a • starFormL) → a = 0)
      ∧ (∃ T : TwoForm →L[ℝ] TwoForm,
            T ∈ Cent starFormL ∧ IsSkewAdj gForm T ∧ IsSkewAdj eForm T ∧ T ≠ 0
              ∧ T ∉ PhaseAlg starFormL)
      ∧ (∃ Gam : Spin → Spin → (TwoForm →L[ℝ] TwoForm),
            DirLinear Gam ∧ JCompat starFormL Gam ∧ MetricCompat gFormL Gam ∧
              (∀ a : Spin → Spin →L[ℝ] ℝ, Gam ≠ phaseConn starFormL a)) := by
  refine ⟨finrank_TwoForm, gForm_symm, fun _ h => gForm_nondeg h, starFormL_selfAdj_gForm,
    fun _ h => phaseLine_meets_gForm_skew_trivially h,
    ⟨witnessOp, witnessOp_mem_cent, witnessOp_skew_gForm, witnessOp_skew_eForm,
      witnessOp_ne_zero, witnessOp_not_phaseAlg⟩,
    metric_and_J_compat_does_not_force_phase_valued⟩

/-- **The conditional positive result.**  The reduction *does* hold in the one-complex-
dimensional regime; this is a classification theorem about abstract `J`-modules of real
dimension two and must not be applied to the project carrier, whose real dimension is six. -/
theorem task19_conditional_two_dimensional
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {J : M →L[ℝ] M}
    (hJ : ∀ v : M, J (J v) = -v) (h : M →L[ℝ] M →L[ℝ] ℝ) (hsym : ∀ v w : M, h v w = h w v)
    (hpos : ∀ v : M, v ≠ 0 → 0 < h v v) (hdim : finrank ℝ M = 2)
    (hJskew : IsSkewAdj (fun v w => h v w) J)
    {T : M →L[ℝ] M} (hcomm : T ∈ Cent J) (hskew : IsSkewAdj (fun v w => h v w) T) :
    ∃! a : ℝ, T = a • J :=
  cent_skew_eq_phase_of_finrank_two hJ h hsym hpos hdim hJskew hcomm hskew

/-! ## Axiom audit -/

#print axioms finrank_TwoForm
#print axioms gForm_frame
#print axioms gForm_symm
#print axioms gForm_nondeg
#print axioms starFormL_selfAdj_gForm
#print axioms starFormL_skew_eForm
#print axioms metricCompat_iff_skew
#print axioms cent_skew_eq_phase_of_finrank_two
#print axioms smul_J_skew_eq_zero
#print axioms witnessOp_mem_cent
#print axioms witnessOp_skew_gForm
#print axioms witnessOp_skew_eForm
#print axioms witnessOp_not_phaseAlg
#print axioms witnessOp_not_phaseLine
#print axioms phaseLine_meets_gForm_skew_trivially
#print axioms cent_inter_skew_gForm_strictly_larger
#print axioms cent_inter_skew_eForm_strictly_larger
#print axioms metric_and_J_compat_does_not_force_phase_valued
#print axioms euclidean_metric_and_J_compat_does_not_force_phase_valued
#print axioms planeA_ne_planeB
#print axioms coefficient_one_form_not_selected
#print axioms task19_phase_reduction_fails
#print axioms task19_conditional_two_dimensional
#print axioms centVerdict_not_two_dimensional
#print axioms intersectionVerdictCanonical_not_exactly_RJ
#print axioms intersectionVerdictEuclidean_not_exactly_RJ
#print axioms reductionVerdict_not_yes

end Task19
