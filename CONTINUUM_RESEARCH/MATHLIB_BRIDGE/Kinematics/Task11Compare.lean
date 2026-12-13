import Kinematics.CompatibilityImports
import Kinematics.Task10Shell
import Kinematics.Task11ShellIntrinsic
import Kinematics.Task11HyperbolicMetric

/-!
# Task 11 : the comparison layer (downstream only)

This module is *not* intrinsic and is imported by no intrinsic Task-11 module.  It records
the optional cross-checks between the repaired intrinsic Task-11 theorems and the older
Task-10 statements that went through the Hermitian comparison layer.

Status of every result here: `STANDARD_IDENTIFICATION` / cross-check.
-/

noncomputable section

namespace Task11

open Task9 Task10

/-- The Task-11 spatial reflection is the Task-10 one. -/
theorem spatialReflI_eq_spatialRefl : spatialReflI = Task10.spatialRefl := by
  refine LinearEquiv.ext fun x => ?_
  rfl

/-- **Optional cross-check.**  The determinant `-1` obtained intrinsically agrees with the
value Task 10 computed through `Herm₂(ℂ)` and the Task-8 matrix reflection.  This theorem is
a cross-check only: no intrinsic Task-11 theorem depends on it. -/
theorem spatialRefl_det_crosscheck :
    LinearMap.det (Task10.spatialRefl : Spin →ₗ[ℝ] Spin)
      = LinearMap.det (spatialReflI : Spin →ₗ[ℝ] Spin) := by
  rw [spatialReflI_eq_spatialRefl]

/-- **Optional cross-check.**  The intrinsic determinant dichotomy agrees with the Task-10
transported one. -/
theorem det_sq_crosscheck {F : Spin ≃ₗ[ℝ] Spin} (hF : IsGLorWide F) :
    (LinearMap.det (F : Spin →ₗ[ℝ] Spin)) ^ 2 = 1 ∧
    (LinearMap.det (F : Spin →ₗ[ℝ] Spin)) ^ 2 = 1 :=
  ⟨det_sq_of_NS_preserving hF.1, Task10.det_sq_of_GLorWide hF⟩

/-- **C5 (identification of the stabilizer).**  The intrinsic stabilizer `K` of the
canonical unit consists exactly of the maps `id ⊕ R` with `R` an orientation-preserving
isometry of the primitive Euclidean space `(V, ⟪·,·⟫)`.  The group-theoretic content is
Task 10's `stabOne_iff` (whose own proof closure is comparison-free, as the Phase-I audit
verifies); it is restated here only because it lives in a module that also hosts the old
comparison-based shell proof. -/
theorem stabK_iff_rotation (F : GLor) :
    F ∈ StabK ↔ ∃ R : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), R ∈ RotV ∧
      (F : Spin ≃ₗ[ℝ] Spin) = rotToSpin R := by
  rw [mem_stabK]
  constructor
  · intro h
    exact (Task10.stabOne_iff (F : Spin ≃ₗ[ℝ] Spin)).1 ⟨F.2, h⟩
  · intro h
    exact ((Task10.stabOne_iff (F : Spin ≃ₗ[ℝ] Spin)).2 h).2

end Task11
