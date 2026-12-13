import Kinematics.CompatibilityImports
import Kinematics.Task15Carrier
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Task 15, Stage I : canonical local differential structure on the affine carrier

Everything in this module is a **canonical construction** on the frozen carrier
`𝒮 = Task9.Spin`: a finite-dimensional real normed space.  No connection, no metric and no
manifold datum is used; only mathlib's exterior derivative `extDeriv` for differential forms
on a normed space (Mathlib.Analysis.Calculus.DifferentialForm.Basic).

* `Form k` — a differential `k`-form on the carrier is a map `𝒮 → 𝒮 [⋀^Fin k]→L[ℝ] ℝ`.
  (Real-valued; the same definition with values in any normed space gives vector-valued
  forms.)
* `IsSmoothForm` — `C^∞`.
* `IsSmoothForm.extDeriv` — the exterior derivative of a smooth form is smooth, so `d` acts
  on the graded space of smooth forms.
* `dd_eq_zero` — `d² = 0` (mathlib `extDeriv_extDeriv`).
* `extDeriv_potential` — if `F = dA` then `dF = 0`.  This is *not* the assumption `dF = 0`
  for arbitrary `F`; the distinction is recorded in `Task15Maxwell`.
* `gauge_redundancy` — `d(A + dχ) = dA`, a consequence of `d² = 0` alone.

The section `linForm` provides the only computational tool needed later: the exterior
derivative of a form `x ↦ ℓ(x) • w` with `ℓ` a linear functional and `w` a constant
alternating form.  Every explicit example and counterexample below is of this shape.
-/

noncomputable section

namespace Task15

open Task9 Task10
open scoped ContDiff

/-- A differential `k`-form on the carrier. -/
abbrev Form (k : ℕ) : Type := Spin → Spin [⋀^Fin k]→L[ℝ] ℝ

/-- Smoothness of a differential form. -/
abbrev IsSmoothForm {k : ℕ} (f : Form k) : Prop := ContDiff ℝ ∞ f

theorem minSmoothness_le_infty : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  simp

/-- The exterior derivative of a smooth form is smooth. -/
theorem IsSmoothForm.extDeriv {k : ℕ} {f : Form k} (h : IsSmoothForm f) :
    IsSmoothForm (_root_.extDeriv f) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Spin ℝ (n := k)).contDiff.comp
    (h.fderiv_right (by simp))

theorem IsSmoothForm.differentiableAt {k : ℕ} {f : Form k} (h : IsSmoothForm f) (x : Spin) :
    DifferentiableAt ℝ f x := (h.differentiable (by simp)).differentiableAt

/-- **`d² = 0`** on the carrier. -/
theorem dd_eq_zero {k : ℕ} {f : Form k} (h : IsSmoothForm f) :
    _root_.extDeriv (_root_.extDeriv f) = 0 :=
  extDeriv_extDeriv h minSmoothness_le_infty

/-- **If `F = dA` then `dF = 0`.**  The hypothesis is the *existence of a potential*, not the
closedness of an arbitrary form. -/
theorem extDeriv_potential {A : Form 1} (hA : IsSmoothForm A) {F : Form 2}
    (hF : F = _root_.extDeriv A) : _root_.extDeriv F = 0 := by
  rw [hF]; exact dd_eq_zero hA

/-- **Gauge redundancy of the potential representation.**  Two potentials differing by an
exact form have the same exterior derivative.  This follows from `d² = 0` only; at this stage
it is an equivalence of descriptions, not a physical symmetry group. -/
theorem gauge_redundancy {A : Form 1} {chi : Form 0} (hA : IsSmoothForm A)
    (hchi : IsSmoothForm chi) :
    _root_.extDeriv (fun x => A x + _root_.extDeriv chi x) = _root_.extDeriv A := by
  funext x
  rw [extDeriv_fun_add (hA.differentiableAt x) (hchi.extDeriv.differentiableAt x),
    dd_eq_zero hchi]
  simp

/-! ## Forms with a linear coefficient

The examples and counterexamples of Stages III and V all have the shape `x ↦ ℓ(x) • w` with
`ℓ : 𝒮 →L[ℝ] ℝ` and `w` a constant alternating form. -/

/-- The `k`-form `x ↦ ℓ(x) • w`. -/
def linForm {k : ℕ} (l : Spin →L[ℝ] ℝ) (w : Spin [⋀^Fin k]→L[ℝ] ℝ) : Form k :=
  fun x => (l x) • w

theorem linForm_smooth {k : ℕ} (l : Spin →L[ℝ] ℝ) (w : Spin [⋀^Fin k]→L[ℝ] ℝ) :
    IsSmoothForm (linForm l w) := (l.smulRight w).contDiff

/-- The exterior derivative of `x ↦ ℓ(x) • w` is the constant form `ℓ ∧ w`. -/
theorem extDeriv_linForm {k : ℕ} (l : Spin →L[ℝ] ℝ) (w : Spin [⋀^Fin k]→L[ℝ] ℝ)
    (x : Spin) (v : Fin (k + 1) → Spin) :
    _root_.extDeriv (linForm l w) x v = ∑ i, (-1) ^ i.val • (l (v i) * w (i.removeNth v)) := by
  rw [extDeriv_apply ((linForm_smooth l w).differentiableAt x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hfun : (fun y => linForm l w y (i.removeNth v)) = fun y => l y * w (i.removeNth v) := rfl
  rw [hfun, fderiv_mul_const l.differentiableAt _]
  simp
  ring

/-- A constant form is closed. -/
theorem extDeriv_const {k : ℕ} (w : Spin [⋀^Fin k]→L[ℝ] ℝ) :
    _root_.extDeriv (fun _ : Spin => w) = 0 := by
  funext x
  have h : fderiv ℝ (fun _ : Spin => w) x = 0 := fderiv_const_apply w
  rw [_root_.extDeriv, h]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Spin ℝ)

end Task15
