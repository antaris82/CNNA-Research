import Kinematics.CompatibilityImports
import Kinematics.Task18PhaseConnection

/-!
# Task 18, Part I : the abelian curvature `f = da`

Inside the *restricted* phase-valued branch of Part G the connection is determined by a real
1-form.  This module puts that 1-form into the Task-15 exterior-calculus language, so that
the Task-15 infrastructure (`extDeriv`, `d² = 0`) can be reused verbatim, and then defines
and studies the curvature.

* `zeroForm`, `scalarOf` : the (trivial) dictionary between scalar functions and `Form 0`.
  `dScal θ = d(zeroForm θ)` is the exterior derivative of a scalar, and
  `dScal_apply : dScal θ x v = dθ(v 0)`.
* `aClm A x : Spin →L[ℝ] ℝ` : the direction-linear coefficient of a `Form 1`.
* `connOfForm J A = phaseConn J (aClm A)` : the phase-valued connection attached to a real
  1-form.
* `gaugeT_connOfForm` : the Part-H transformation law in `Form`-language,

  ```
  gaugeT J θ (connOfForm J A) = connOfForm J (A - dθ).
  ```

* `curv A = d A` : the curvature 2-form of that connection, defined intrinsically.  It is
  *not* called an electromagnetic field anywhere.
* `curv_gauge_invariant` : `f' = f`, i.e. `d(A - dθ) = dA`;
* `curv_closed` : `df = 0`, straight from `d² = 0` (Task 15).

Both curvature facts consume the already proved Task-15 exterior-derivative infrastructure;
nothing new about `d` is assumed.
-/

noncomputable section

namespace Task18

open Task9 Task10 Task15 Task16
open scoped ContDiff

/-! ## Scalars as `0`-forms -/

/-- The `0`-form attached to a scalar function. -/
def zeroForm (th : Spin → ℝ) : Form 0 :=
  fun x => th x • ContinuousAlternatingMap.constOfIsEmpty ℝ Spin (Fin 0) (1 : ℝ)

@[simp] theorem zeroForm_apply (th : Spin → ℝ) (x : Spin) (v : Fin 0 → Spin) :
    zeroForm th x v = th x := by simp [zeroForm]

theorem zeroForm_smooth {th : Spin → ℝ} (h : ContDiff ℝ ∞ th) : IsSmoothForm (zeroForm th) :=
  h.smul contDiff_const

/-- The scalar function underlying a `0`-form. -/
def scalarOf (chi : Form 0) : Spin → ℝ := fun x => chi x ![]

theorem zeroForm_scalarOf (chi : Form 0) : zeroForm (scalarOf chi) = chi := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [zeroForm_apply, scalarOf]
  congr 1
  exact Subsingleton.elim _ _

theorem scalarOf_smooth {chi : Form 0} (h : IsSmoothForm chi) : ContDiff ℝ ∞ (scalarOf chi) :=
  (ContinuousAlternatingMap.apply ℝ Spin ℝ ![]).contDiff.comp h

/-- The exterior derivative of a scalar, as a `1`-form. -/
def dScal (th : Spin → ℝ) : Form 1 := _root_.extDeriv (zeroForm th)

theorem dScal_apply {th : Spin → ℝ} {x : Spin} (h : DifferentiableAt ℝ th x)
    (v : Fin 1 → Spin) : dScal th x v = fderiv ℝ th x (v 0) := by
  rw [dScal, extDeriv_apply (h.smul_const _)]
  simp

theorem dScal_smooth {th : Spin → ℝ} (h : ContDiff ℝ ∞ th) : IsSmoothForm (dScal th) :=
  (zeroForm_smooth h).extDeriv

/-! ## The direction-linear coefficient of a `1`-form -/

/-- The coefficient `u ↦ A x (u)` of a `1`-form, as a continuous linear functional. -/
def aClm (A : Form 1) (x : Spin) : Spin →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ Spin ℝ (0 : Fin 1)).symm (A x)

@[simp] theorem aClm_apply (A : Form 1) (x u : Spin) : aClm A x u = A x (fun _ => u) := by
  simp [aClm]

theorem aClm_dScal {th : Spin → ℝ} {x : Spin} (h : DifferentiableAt ℝ th x) :
    aClm (dScal th) x = fderiv ℝ th x :=
  ContinuousLinearMap.ext fun u => by rw [aClm_apply, dScal_apply h]

/-- The canonical reparameterization `χ = -θ`: subtracting `dθ` is adding `d(-θ)`. -/
theorem dScal_neg {th : Spin → ℝ} (hth : Differentiable ℝ th) :
    dScal (fun y => -(th y)) = fun x => -(dScal th x) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have h1 : DifferentiableAt ℝ (fun y => -(th y)) x := (hth x).neg
  rw [dScal_apply h1, ContinuousAlternatingMap.neg_apply, dScal_apply (hth x)]
  simp

theorem sub_dScal_eq_add_dScal_neg {th : Spin → ℝ} (hth : Differentiable ℝ th) (A : Form 1) :
    (fun x => A x - dScal th x) = fun x => A x + dScal (fun y => -(th y)) x := by
  funext x
  rw [dScal_neg hth]
  exact sub_eq_add_neg _ _

section Abstract

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The phase-valued connection attached to a real `1`-form. -/
def connOfForm (J : M →L[ℝ] M) (A : Form 1) : Spin → Spin → (M →L[ℝ] M) :=
  phaseConn J (aClm A)

theorem connOfForm_dirLinear (J : M →L[ℝ] M) (A : Form 1) : DirLinear (connOfForm J A) :=
  phaseConn_dirLinear _ _

theorem connOfForm_jCompat (J : M →L[ℝ] M) (A : Form 1) : JCompat J (connOfForm J A) :=
  phaseConn_jCompat _ _

/-- **Part H in `Form` language.**  The Task-16 gauge transform of the phase-valued
connection attached to `A` is the phase-valued connection attached to `A - dθ`. -/
theorem gaugeT_connOfForm {J : M →L[ℝ] M} (hJ : ∀ v : M, J (J v) = -v) {th : Spin → ℝ}
    (hth : Differentiable ℝ th) (A : Form 1) :
    gaugeT J th (connOfForm J A) = connOfForm J (fun x => A x - dScal th x) := by
  rw [connOfForm, gaugeT_phaseConn hJ]
  congr 1
  funext x
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [sub_apply, aClm_apply,
    ContinuousAlternatingMap.sub_apply, dScal_apply (hth x)]

end Abstract

/-! ## The curvature -/

/-- The curvature `2`-form of the phase-valued connection with 1-form `A`, defined
intrinsically as `f := dA`.  No electromagnetic interpretation is attached. -/
def curv (A : Form 1) : Form 2 := _root_.extDeriv A

/-- **Part I.1 (invariance).**  The curvature is unchanged by the derived gauge
transformation `a ↦ a - dθ`. -/
theorem curv_gauge_invariant {A : Form 1} (hA : IsSmoothForm A) {th : Spin → ℝ}
    (hth : ContDiff ℝ ∞ th) : curv (fun x => A x - dScal th x) = curv A := by
  rw [curv, curv, sub_dScal_eq_add_dScal_neg (hth.differentiable (by simp)) A]
  exact gauge_redundancy hA (zeroForm_smooth hth.neg)

/-- **Part I.2 (closedness).**  `df = 0`, directly from `d² = 0`. -/
theorem curv_closed {A : Form 1} (hA : IsSmoothForm A) : _root_.extDeriv (curv A) = 0 :=
  dd_eq_zero hA

/-- Smoothness of the curvature. -/
theorem curv_smooth {A : Form 1} (hA : IsSmoothForm A) : IsSmoothForm (curv A) := hA.extDeriv

/-- **Part I (packaged).**  For every smooth real connection 1-form `A` and every smooth
phase function `θ`: the phase-valued connection is a genuine (direction-linear,
`J`-compatible) connection, its 1-form transforms as `A ↦ A - dθ`, and its curvature
`f = dA` is invariant under that transformation and closed. -/
theorem task18_abelian_curvature {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {J : M →L[ℝ] M} (hJ : ∀ v : M, J (J v) = -v) {A : Form 1} (hA : IsSmoothForm A)
    {th : Spin → ℝ} (hth : ContDiff ℝ ∞ th) :
    DirLinear (connOfForm J A) ∧ JCompat J (connOfForm J A)
      ∧ gaugeT J th (connOfForm J A) = connOfForm J (fun x => A x - dScal th x)
      ∧ curv (fun x => A x - dScal th x) = curv A
      ∧ _root_.extDeriv (curv A) = 0 :=
  ⟨connOfForm_dirLinear J A, connOfForm_jCompat J A,
    gaugeT_connOfForm hJ (hth.differentiable (by simp)) A,
    curv_gauge_invariant hA hth, curv_closed hA⟩

end Task18
