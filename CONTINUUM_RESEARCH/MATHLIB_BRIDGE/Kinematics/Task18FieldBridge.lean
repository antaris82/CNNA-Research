import Kinematics.CompatibilityImports
import Kinematics.Task18Curvature

/-!
# Task 18, Parts J/K/L : comparison with the Task-15 sectors

**Part J — curvature sector vs. exact 2-form sector.**  Two precise questions are asked and
both are answered affirmatively:

* `phaseCurvature_isExact` : every Task-18 abelian curvature is an exact Task-15 `F`;
* `isExact_phaseCurvature` : every exact Task-15 `F` is realized as the curvature of an
  actual phase-valued connection `connOfForm J A`;

hence `task18_curvature_eq_task15_exact_sector` :

```
IsPhaseConnCurvature J = IsExactF          (TASK18_CURVATURE = TASK15_EXACT_F_SECTOR)
```

and `exact_sector_is_proper` shows the qualification matters: there is a smooth Task-15
2-form which is *not* exact (it is not even closed), so the identification is with the exact
sector and **not** with all Task-15 `F`.  No Poincaré lemma is invoked anywhere.

**Part K — the two potential transformations.**  `gaugeRel18_iff_gaugeRel15` :
`A ↦ A - dθ` and `A ↦ A + dχ` generate the *same* relation on smooth 1-forms, under the
canonical reparameterization `χ = -θ` (`SAME_EQUIVALENCE_RELATION_UP_TO_SIGN`, realized by an
explicit bijective substitution rather than by renaming).

**Part L — generic `J`-phase vs. Hodge phase.**  Instantiating the generic Task-16 phase
operator at `M = ` alternating 2-forms and `J = ` the (continuous) Hodge operator
`starFormL` returns *exactly* the Task-15 Hodge phase `Task15.phaseRotForm`
(`hodge_phase_is_instance_of_generic_J_phase`).  This concerns the 2-form sector only; no
statement about the spinor module's phase is made or implied.
-/

noncomputable section

namespace Task18

open Task9 Task10 Task15 Task16
open scoped ContDiff

/-! ## Part J. The curvature sector -/

/-- A Task-15 2-form is *exact* when it has a smooth potential. -/
def IsExactF (F : Form 2) : Prop := ∃ A : Form 1, IsSmoothForm A ∧ F = _root_.extDeriv A

section Abstract

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- A Task-15 2-form is a *Task-18 abelian curvature* when it is the curvature `f = da` of an
actual phase-valued connection on the trivial bundle with fibre `M`. -/
def IsPhaseConnCurvature (J : M →L[ℝ] M) (F : Form 2) : Prop :=
  ∃ (Gam : Spin → Spin → (M →L[ℝ] M)) (A : Form 1),
    IsSmoothForm A ∧ Gam = connOfForm J A ∧ F = curv A

/-- **J.1.**  Every Task-18 abelian curvature is an exact Task-15 field. -/
theorem phaseCurvature_isExact {J : M →L[ℝ] M} {F : Form 2}
    (h : IsPhaseConnCurvature J F) : IsExactF F := by
  obtain ⟨_, A, hA, _, hF⟩ := h
  exact ⟨A, hA, hF⟩

/-- **J.2.**  Every exact Task-15 field is the curvature of a phase-valued connection. -/
theorem isExact_phaseCurvature {J : M →L[ℝ] M} {F : Form 2} (h : IsExactF F) :
    IsPhaseConnCurvature J F := by
  obtain ⟨A, hA, hF⟩ := h
  exact ⟨connOfForm J A, A, hA, rfl, hF⟩

/-- **Part J (main comparison).**  `TASK18_CURVATURE = TASK15_EXACT_F_SECTOR`. -/
theorem task18_curvature_eq_task15_exact_sector (J : M →L[ℝ] M) (F : Form 2) :
    IsPhaseConnCurvature J F ↔ IsExactF F :=
  ⟨phaseCurvature_isExact, isExact_phaseCurvature⟩

/-- Realizing connection and curvature together: the connection produced in `J.2` really is a
direction-linear, `J`-compatible connection whose curvature is the given exact field, and
whose curvature is closed. -/
theorem exact_field_realized_by_connection {J : M →L[ℝ] M} {F : Form 2} (h : IsExactF F) :
    ∃ (Gam : Spin → Spin → (M →L[ℝ] M)) (A : Form 1), IsSmoothForm A ∧
      Gam = connOfForm J A ∧ DirLinear Gam ∧ JCompat J Gam ∧ F = curv A ∧
      _root_.extDeriv F = 0 := by
  obtain ⟨A, hA, hF⟩ := h
  refine ⟨connOfForm J A, A, hA, rfl, connOfForm_dirLinear J A, connOfForm_jCompat J A, hF, ?_⟩
  rw [hF]
  exact curv_closed hA

end Abstract

/-- A smooth 2-form which is not closed: the Hodge dual of the Task-15 witness field. -/
def Fnotclosed : Form 2 := linForm tCoord (-musAlt2 (bvec 1) (bvec 2))

theorem Fnotclosed_smooth : IsSmoothForm Fnotclosed := linForm_smooth _ _

theorem extDeriv_Fnotclosed_ne_zero : _root_.extDeriv Fnotclosed ≠ 0 := by
  have h := extDeriv_star_Fex_ne_zero
  rw [star_Fex] at h
  exact h

/-- **Part J (sharpness).**  The exact sector is a *proper* subclass of the smooth Task-15
2-forms: `Fnotclosed` is smooth but not exact, because it is not even closed.  Hence the
identification of the Task-18 curvature sector is with the exact sector, not with all `F`.
No global closed-versus-exact statement (Poincaré lemma) is used or claimed. -/
theorem exact_sector_is_proper : ∃ F : Form 2, IsSmoothForm F ∧ ¬ IsExactF F := by
  refine ⟨Fnotclosed, Fnotclosed_smooth, ?_⟩
  rintro ⟨A, hA, hF⟩
  exact extDeriv_Fnotclosed_ne_zero (by rw [hF]; exact dd_eq_zero hA)

/-! ## Part K. The two potential transformations -/

/-- The Task-15 redundancy relation `A ↦ A + dχ` on smooth potentials. -/
def GaugeRel15 (A B : Form 1) : Prop :=
  ∃ chi : Form 0, IsSmoothForm chi ∧ B = fun x => A x + _root_.extDeriv chi x

/-- The Task-18 derived relation `a ↦ a - dθ` on connection 1-forms. -/
def GaugeRel18 (A B : Form 1) : Prop :=
  ∃ th : Spin → ℝ, ContDiff ℝ ∞ th ∧ B = fun x => A x - dScal th x

/-- **Part K.**  The two relations coincide, by the canonical reparameterization `χ = -θ`.
Neither is obtained by renaming the other: the substitution is exhibited in both
directions. -/
theorem gaugeRel18_iff_gaugeRel15 (A B : Form 1) : GaugeRel18 A B ↔ GaugeRel15 A B := by
  constructor
  · rintro ⟨th, hth, hB⟩
    refine ⟨zeroForm (fun y => -(th y)), zeroForm_smooth hth.neg, ?_⟩
    rw [hB, sub_dScal_eq_add_dScal_neg (hth.differentiable (by simp)) A]
    rfl
  · rintro ⟨chi, hchi, hB⟩
    refine ⟨fun y => -(scalarOf chi y), (scalarOf_smooth hchi).neg, ?_⟩
    have hdiff : Differentiable ℝ (scalarOf chi) :=
      (scalarOf_smooth hchi).differentiable (by simp)
    have hstep : dScal (fun y => -(scalarOf chi y)) = fun x => -(_root_.extDeriv chi x) := by
      rw [dScal_neg hdiff]
      funext x
      rw [dScal, zeroForm_scalarOf]
    rw [hB, hstep]
    funext x
    exact (sub_neg_eq_add _ _).symm

/-! ## Part L. The Hodge phase as an instance of the generic `J`-phase -/

instance : FiniteDimensional ℝ (Spin [⋀^Fin 2]→L[ℝ] ℝ) := Module.Finite.equiv musEquiv

/-- The Hodge operator on alternating 2-forms as a *continuous* linear map; continuity is
automatic, the space being finite dimensional. -/
def starFormL : (Spin [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Spin [⋀^Fin 2]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap starForm

@[simp] theorem starFormL_apply (psi : Spin [⋀^Fin 2]→L[ℝ] ℝ) : starFormL psi = starForm psi :=
  rfl

/-- `starFormL` is a genuine complex structure, so the generic Task-16 construction applies to
it. -/
theorem starFormL_sq (psi : Spin [⋀^Fin 2]→L[ℝ] ℝ) : starFormL (starFormL psi) = -psi :=
  starForm_starForm psi

/-- **Part L.**  `HODGE_PHASE_IS_INSTANCE_OF_GENERIC_J_PHASE`: the Task-15 Hodge-generated
phase action on alternating 2-forms is *exactly* the generic Task-16 phase operator
instantiated at `J = starFormL`.

This is a statement about the 2-form sector only.  It does **not** say that the Hodge phase
agrees with the phase acting on the comparison-assisted spinor module; that would require an
explicit intertwiner, which is not constructed here. -/
theorem hodge_phase_is_instance_of_generic_J_phase (t : ℝ) (psi : Spin [⋀^Fin 2]→L[ℝ] ℝ) :
    phaseOp starFormL t psi = phaseRotForm t psi := by
  simp [phaseOp_apply, phaseRotForm_apply]

theorem hodge_phase_eq_generic_J_phase_fun (t : ℝ) :
    ⇑(phaseOp starFormL t) = ⇑(phaseRotForm t) :=
  funext fun psi => hodge_phase_is_instance_of_generic_J_phase t psi

end Task18
