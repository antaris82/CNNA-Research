import Kinematics.CompatibilityImports
import Kinematics.Task6Complex

/-!
# Task 7, Part D : can the complex scalars emerge from a real carrier?

* `D1`  a central `J` with `J² = -1` in a real unital algebra **is** a complex scalar action,
  and conversely every complex algebra carries the canonical central `J = i·1`.  So the two
  data are interchangeable: an *equivalent reformulation*, not a derivation.
* `D2`  in `M₂(ℂ)` viewed as a real algebra the central square roots of `-1` are exactly
  `± i I` (Task 6, restated here in the Part-D language): once the real algebra is fixed the
  complex structure is unique up to conjugation.
* `D3`  the sector data do *not* produce a central `J`: `e - e†` squares to `-I` but is not
  central, while `p - q` and `e + e†` square to `+I`.  So a complex structure arising from
  two sectors and a cross channel acts by multiplication, and lies outside the centre.
* `D4`  the purely algebraic commuting/anticommuting branching, and the quaternion package
  realized inside `M₂(ℂ)`.

Nothing here derives `J` from weaker real data; the honest classification is recorded in
`REPORT_TASK7.md`.
-/

noncomputable section

open Matrix Complex

namespace Task7
namespace ComplexStructure

/-! ## D1 : a central complex structure is a complex scalar action -/

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The candidate scalar action `a + i b ↦ a·1 + b·J`. -/
def cxHom (J : A) (hJ : J * J = -1) : ℂ →+* A where
  toFun z := z.re • (1 : A) + z.im • J
  map_one' := by simp
  map_mul' z w := by
    have hmul : (z.re • (1 : A) + z.im • J) * (w.re • (1 : A) + w.im • J)
        = (z.re * w.re) • (1 : A) + (z.re * w.im) • J + (z.im * w.re) • J
          + (z.im * w.im) • (J * J) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [hmul, hJ]
    simp only [Complex.mul_re, Complex.mul_im, smul_neg, sub_smul, add_smul]
    abel
  map_zero' := by simp
  map_add' z w := by
    simp [Complex.add_re, Complex.add_im, add_smul]
    abel

@[simp] theorem cxHom_apply (J : A) (hJ : J * J = -1) (z : ℂ) :
    cxHom J hJ z = z.re • (1 : A) + z.im • J := rfl

/-- **D1.**  The action of `a + i b` on `x` is `a x + b (J x)`, as required. -/
theorem cxHom_mul (J : A) (hJ : J * J = -1) (z : ℂ) (x : A) :
    cxHom J hJ z * x = z.re • x + z.im • (J * x) := by
  simp [add_mul]

/-- **D1.**  If `J` is central, the scalar action is central, so it makes `A` a complex
algebra. -/
theorem cxHom_central (J : A) (hJ : J * J = -1) (hcent : ∀ x : A, J * x = x * J)
    (z : ℂ) (x : A) : cxHom J hJ z * x = x * cxHom J hJ z := by
  simp only [cxHom_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hcent x]

/-- **D1.**  The resulting complex algebra structure on the real algebra `A`. -/
@[instance_reducible] def cxAlgebra (J : A) (hJ : J * J = -1) (hcent : ∀ x : A, J * x = x * J) : Algebra ℂ A :=
  (cxHom J hJ).toAlgebra' (fun z x => cxHom_central J hJ hcent z x)

/-- **D1 (converse).**  Every complex algebra, viewed as a real algebra, carries the
canonical central element `J = i·1` with `J² = -1`. -/
theorem complex_gives_central_J {A : Type*} [Ring A] [Algebra ℂ A] :
    (algebraMap ℂ A Complex.I) * (algebraMap ℂ A Complex.I) = -1 ∧
      ∀ x : A, (algebraMap ℂ A Complex.I) * x = x * (algebraMap ℂ A Complex.I) := by
  constructor
  · rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  · intro x
    exact Algebra.commutes Complex.I x

/-! ## D2 : uniqueness up to orientation -/

/-- **D2.**  In `M₂(ℂ)` the central square roots of `-1` are exactly `± i I`.  This is the
Task-6 statement, recorded here as the Part-D uniqueness result: once the real algebra is
fixed, the complex scalar structure is unique up to complex conjugation.  It does **not**
derive `J` from weaker real data. -/
theorem central_sqrt_neg_one_unique (J : Herm2.M2) (hcent : ∀ X : Herm2.M2, J * X = X * J) :
    J * J = -1 ↔ J = Complex.I • (1 : Herm2.M2) ∨ J = (-Complex.I) • (1 : Herm2.M2) :=
  Carrier.central_sq_eq_neg_one J hcent

/-! ## D3 : do two sectors and a cross channel generate a central `J`? -/

/-- `p - q = σ₃` squares to `+I`, not `-I`. -/
theorem sector_difference_sq : (Herm2.PP - Herm2.PM) * (Herm2.PP - Herm2.PM) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Herm2.PP, Herm2.PM, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `e + e†` squares to `+I`. -/
theorem cross_sum_sq : (Herm2.E12 + Herm2.E21) * (Herm2.E12 + Herm2.E21) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Herm2.E12, Herm2.E21, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `e - e†` squares to `-I`: a complex structure *is* produced by the sector data. -/
theorem cross_difference_sq : (Herm2.E12 - Herm2.E21) * (Herm2.E12 - Herm2.E21) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Herm2.E12, Herm2.E21, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **D3 (the obstruction).**  But `e - e†` is **not** central, so it does not define a
complex *scalar* structure: it acts by left multiplication only. -/
theorem cross_difference_not_central :
    ¬ (∀ X : Herm2.M2, (Herm2.E12 - Herm2.E21) * X = X * (Herm2.E12 - Herm2.E21)) := by
  intro h
  have := h Herm2.PP
  have h00 := congrFun (congrFun this 1) 0
  simp [Herm2.E12, Herm2.E21, Herm2.PP, Matrix.mul_apply, Fin.sum_univ_succ] at h00

/-- **D3 (summary).**  The sector data give an operator squaring to `-1` which is not
central; the centre of `M₂(ℂ)` consists of the complex scalars, so no combination of
`p, q, e, e†` of this kind can be a central complex structure unless it is a scalar. -/
theorem sector_complex_structure_not_central :
    (Herm2.E12 - Herm2.E21) * (Herm2.E12 - Herm2.E21) = -1 ∧
      ¬ (∀ X : Herm2.M2, (Herm2.E12 - Herm2.E21) * X = X * (Herm2.E12 - Herm2.E21)) :=
  ⟨cross_difference_sq, cross_difference_not_central⟩

/-! ## D4 : commuting versus anticommuting branching -/

variable {R : Type*} [Ring R]

/-- **D4 (commuting case).**  Two commuting complex structures give a *split* structure:
`(J₁J₂)² = +1`. -/
theorem commuting_branch {J₁ J₂ : R} (h₁ : J₁ * J₁ = -1) (h₂ : J₂ * J₂ = -1)
    (hc : J₁ * J₂ = J₂ * J₁) : (J₁ * J₂) * (J₁ * J₂) = 1 := by
  calc (J₁ * J₂) * (J₁ * J₂) = J₁ * (J₂ * J₁) * J₂ := by noncomm_ring
    _ = J₁ * (J₁ * J₂) * J₂ := by rw [hc]
    _ = (J₁ * J₁) * (J₂ * J₂) := by noncomm_ring
    _ = 1 := by rw [h₁, h₂]; simp

/-- **D4 (anticommuting case).**  Two anticommuting complex structures give a *quaternionic*
structure: `(J₁J₂)² = -1`. -/
theorem anticommuting_branch {J₁ J₂ : R} (h₁ : J₁ * J₁ = -1) (h₂ : J₂ * J₂ = -1)
    (hc : J₁ * J₂ = -(J₂ * J₁)) : (J₁ * J₂) * (J₁ * J₂) = -1 := by
  calc (J₁ * J₂) * (J₁ * J₂) = J₁ * (J₂ * J₁) * J₂ := by noncomm_ring
    _ = J₁ * (-(J₁ * J₂)) * J₂ := by
        rw [show J₂ * J₁ = -(J₁ * J₂) by rw [hc, neg_neg]]
    _ = -((J₁ * J₁) * (J₂ * J₂)) := by noncomm_ring
    _ = -1 := by rw [h₁, h₂]; simp

/-! ### The quaternion package inside `M₂(ℂ)` -/

/-- `I = e - e†`. -/
def qI : Herm2.M2 := Herm2.E12 - Herm2.E21
/-- `J = i(e + e†)`. -/
def qJ : Herm2.M2 := Complex.I • (Herm2.E12 + Herm2.E21)
/-- `K = IJ`. -/
def qK : Herm2.M2 := qI * qJ

theorem qI_sq : qI * qI = -1 := cross_difference_sq

theorem qJ_sq : qJ * qJ = -1 := by
  rw [qJ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, cross_sum_sq]
  simp

theorem qI_qJ_anticomm : qI * qJ = -(qJ * qI) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qI, qJ, Herm2.E12, Herm2.E21, Matrix.mul_apply, Fin.sum_univ_succ]

theorem qK_sq : qK * qK = -1 := anticommuting_branch qI_sq qJ_sq qI_qJ_anticomm

/-- **D4.**  The quaternion relations `I² = J² = K² = IJK = -1` hold for the operators built
from the sector data.  This is algebraic infrastructure only: it classifies the operator
relations, and asserts nothing beyond them. -/
theorem quaternion_relations :
    qI * qI = -1 ∧ qJ * qJ = -1 ∧ qK * qK = -1 ∧ qI * qJ * qK = -1 :=
  ⟨qI_sq, qJ_sq, qK_sq, by rw [qK]; exact qK_sq⟩

end ComplexStructure
end Task7
