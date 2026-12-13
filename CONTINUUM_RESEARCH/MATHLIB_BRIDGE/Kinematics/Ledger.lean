import Kinematics.CompatibilityImports
import Kinematics.V3Restriction

/-!
# Sections 20 and 23 : the dependency and obstruction ledger, in formal form

The prose ledger is in `REPORT_SPIN_LORENTZ.md`.  This file collects the statements that can be
*proved* rather than merely asserted:

* what the `1+1` restriction already contains (two complementary diagonal projectors, two real
  diagonal coordinates, the split norm `uv`);
* what the `3+1` carrier adds (a complex off-diagonal coordinate carrying exactly two real
  degrees of freedom, the determinant `uv - |z|²`, a noncommutative ambient algebra, and a
  two-sided `*`-congruence action which — unlike ordinary left multiplication — preserves
  Hermiticity).

No physical interpretation is asserted anywhere.
-/

noncomputable section

open Matrix Complex Herm2

namespace Herm2

/-- **Section 8/20.** A Hermitian matrix is a diagonal split part plus one complex
off-diagonal coordinate. -/
theorem hMat_eq_diag_add_offDiag (T X Y Z : ℝ) :
    hMat T X Y Z = D (T + Z) (T - Z) + offDiag ((X : ℂ) - (Y : ℝ) * I) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMat, D, offDiag, E12, E21]

/-- **Section 20/23.** The determinant of the general Hermitian matrix is `uv - |z|²`, where
`u, v` are the diagonal coordinates and `z` the off-diagonal one. -/
theorem det_diag_add_offDiag (u v : ℝ) (z : ℂ) :
    (D u v + offDiag z).det = ((u * v : ℝ) : ℂ) - (Complex.normSq z : ℝ) := by
  rw [Matrix.det_fin_two]
  simp [D, offDiag, E12, E21, Complex.normSq_apply, Complex.ext_iff]
  ring

/-- **Section 23.** Setting the off-diagonal coordinate to zero removes the two transverse
coordinates and reduces the determinant to the `1+1` split norm `uv`. -/
theorem det_offDiag_zero (u v : ℝ) :
    (D u v + offDiag 0).det = ((u * v : ℝ) : ℂ) := by
  rw [det_diag_add_offDiag]
  simp

/-- **Section 23.** The complex off-diagonal coordinate carries exactly two real degrees of
freedom: `ℂ ≃ℝ ℝ²`. -/
theorem offDiag_two_real_dof : Nonempty (ℂ ≃ₗ[ℝ] (Fin 2 → ℝ)) := ⟨offDiagEquiv⟩

/-- **Section 3/20.** The `3+1` quadratic form written in split-plus-transverse form. -/
theorem Qform_eq_uv_sub (T X Y Z : ℝ) :
    Qform ![T, X, Y, Z] = (T + Z) * (T - Z) - (X ^ 2 + Y ^ 2) := by
  rw [Qform_apply]; ring

end Herm2
