import Kinematics.CompatibilityImports
import Kinematics.Task16Phase

/-!
# Task 18, Part A/B/D : from the Task-16 compensator to connection data

Task 16 introduced the *broad* compensated derivative

```
Task16.covDeriv Λ ψ x u = fderiv ℝ ψ x u + Λ x u (ψ x)
```

with `Λ : Spin → Spin → End(M)` completely arbitrary: no linearity in the direction `u`, no
regularity in the base point `x`, no relation to a complex structure `J`.

This module answers the first arrow of the Task-18 dependency graph:

> *transforming comparison data + tensoriality ⇒ connection data?*

**Part A (direction linearity).**  `covDeriv_dirLinearAt` : if `u ↦ Λ x u` is real-linear
then `u ↦ D_Λ ψ (x,u)` is real-linear for **every** field `ψ`.  `dirLinearAt_of_covDeriv`
is the converse, and it needs only the *constant* fields: if `u ↦ D_Λ ψ (x,u)` is linear for
all constant `ψ` then `u ↦ Λ x u` is linear.  So direction linearity of the compensator is
*equivalent* to direction linearity of the compensated derivative, and the huge Task-16
compensator class collapses exactly onto

```
Γ x : Spin →ₗ[ℝ] End(M)          (`connOfDirLinear`, `connCLMOfDirLinear`)
```

**Part B (Leibniz).**  `covDeriv_leibniz` : the scalar Leibniz rule
`D_Λ (f ψ) = (df) ψ + f · D_Λ ψ` holds — and it holds for *every* compensator, direction
linear or not.  Likewise additivity in `ψ`.  Therefore the *only* connection axiom which is
an additional requirement beyond Task 16 is direction linearity; all remaining Koszul axioms
are automatic.  This is recorded as the predicate `IsKoszulConn` together with
`covDeriv_isKoszulConn` and `dirLinear_iff_isKoszulConn`.

**Part D (stability of the class).**  `dirLinear_gaugeT` : the Task-16 gauge transform
`Task16.gaugeT` maps direction-linear compensators to direction-linear compensators, and
`gaugeT_contDiff` : it preserves smoothness in the base point when the phase function is
smooth.  Without these the Task-16 covariance theorem would live only in the huge class.

No bundle formalism, no gauge group, no physical interpretation is introduced: `Λ` is a field
of endomorphisms and nothing else.
-/

noncomputable section

namespace Task18

open Task9 Task15 Task16
open scoped ContDiff

section Abstract

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-! ## Part A. Direction linearity -/

/-- The compensator is *direction linear at `x`*: `u ↦ Λ x u` is a real-linear map into
`End(M)`.  This is the minimal tensoriality requirement for a covariant derivative. -/
def DirLinearAt (Lam : Spin → Spin → (M →L[ℝ] M)) (x : Spin) : Prop :=
  IsLinearMap ℝ (fun u => Lam x u)

/-- The compensator is direction linear at every base point. -/
def DirLinear (Lam : Spin → Spin → (M →L[ℝ] M)) : Prop :=
  ∀ x, DirLinearAt Lam x

/-- **A.1 (forward direction).**  A direction-linear compensator produces a compensated
derivative which is real-linear in the direction, for *every* field `ψ`. -/
theorem covDeriv_dirLinearAt {Lam : Spin → Spin → (M →L[ℝ] M)} {x : Spin}
    (h : DirLinearAt Lam x) (psi : Spin → M) :
    IsLinearMap ℝ (fun u => covDeriv Lam psi x u) := by
  constructor
  · intro u v
    simp only [covDeriv, h.map_add, map_add, add_apply]
    abel
  · intro c u
    simp only [covDeriv, h.map_smul, map_smul, smul_apply, smul_add]

/-- The compensated derivative of a constant field is the compensator applied to the value. -/
theorem covDeriv_const (Lam : Spin → Spin → (M →L[ℝ] M)) (v : M) (x u : Spin) :
    covDeriv Lam (fun _ => v) x u = Lam x u v := by
  simp [covDeriv]

/-- **A.2 (converse direction).**  If the compensated derivative is direction linear for all
*constant* fields, then the compensator itself is direction linear.  Constant fields alone
suffice, so the converse holds a fortiori for any class of fields containing them. -/
theorem dirLinearAt_of_covDeriv {Lam : Spin → Spin → (M →L[ℝ] M)} {x : Spin}
    (h : ∀ v : M, IsLinearMap ℝ (fun u => covDeriv Lam (fun _ => v) x u)) :
    DirLinearAt Lam x := by
  constructor
  · intro u v
    ext w
    have := (h w).map_add u v
    simpa [covDeriv_const] using this
  · intro c u
    ext w
    have := (h w).map_smul c u
    simpa [covDeriv_const] using this

/-- **A.2′.**  The converse phrased with smooth fields: it is enough that the compensated
derivative be direction linear for every `C^∞` field. -/
theorem dirLinearAt_of_covDeriv_smooth {Lam : Spin → Spin → (M →L[ℝ] M)} {x : Spin}
    (h : ∀ psi : Spin → M, ContDiff ℝ ∞ psi →
      IsLinearMap ℝ (fun u => covDeriv Lam psi x u)) :
    DirLinearAt Lam x :=
  dirLinearAt_of_covDeriv fun v => h (fun _ => v) contDiff_const

/-- **A (equivalence).**  Direction linearity of the compensator is *equivalent* to direction
linearity of the Task-16 compensated derivative on smooth fields. -/
theorem dirLinearAt_iff {Lam : Spin → Spin → (M →L[ℝ] M)} {x : Spin} :
    DirLinearAt Lam x ↔
      ∀ psi : Spin → M, ContDiff ℝ ∞ psi → IsLinearMap ℝ (fun u => covDeriv Lam psi x u) :=
  ⟨fun h psi _ => covDeriv_dirLinearAt h psi, dirLinearAt_of_covDeriv_smooth⟩

/-- The connection coefficient of a direction-linear compensator, as a genuine linear map
`Spin →ₗ[ℝ] End(M)`. -/
def connOfDirLinear (Lam : Spin → Spin → (M →L[ℝ] M)) (h : DirLinear Lam) (x : Spin) :
    Spin →ₗ[ℝ] (M →L[ℝ] M) :=
  (h x).mk' _

@[simp] theorem connOfDirLinear_apply (Lam : Spin → Spin → (M →L[ℝ] M)) (h : DirLinear Lam)
    (x u : Spin) : connOfDirLinear Lam h x u = Lam x u := rfl

/-- The same coefficient as a *continuous* linear map; automatic because the carrier is
finite dimensional. -/
def connCLMOfDirLinear (Lam : Spin → Spin → (M →L[ℝ] M)) (h : DirLinear Lam) (x : Spin) :
    Spin →L[ℝ] (M →L[ℝ] M) :=
  LinearMap.toContinuousLinearMap (connOfDirLinear Lam h x)

@[simp] theorem connCLMOfDirLinear_apply (Lam : Spin → Spin → (M →L[ℝ] M)) (h : DirLinear Lam)
    (x u : Spin) : connCLMOfDirLinear Lam h x u = Lam x u := rfl

/-- Conversely, every linear-map-valued field of coefficients is a direction-linear
compensator, so the two descriptions are the same class of objects. -/
theorem dirLinear_of_linearMap (G : Spin → (Spin →ₗ[ℝ] (M →L[ℝ] M))) :
    DirLinear (fun x u => G x u) :=
  fun x => ⟨fun u v => by simp, fun c u => by simp⟩

/-! ## Part B. The Leibniz rule and the remaining connection axioms -/

/-- **B (scalar Leibniz rule).**  For every compensator whatsoever,
`D_Λ (f ψ) = (df) · ψ + f · D_Λ ψ`.  No direction linearity and no smoothness of `Λ` is
needed: the Leibniz rule is a property of the *ansatz* `d + Λ`, and it is the pointwise
linearity of `Λ x u` on the fibre which supplies it. -/
theorem covDeriv_leibniz (Lam : Spin → Spin → (M →L[ℝ] M)) {f : Spin → ℝ} {psi : Spin → M}
    {x : Spin} (hf : DifferentiableAt ℝ f x) (hpsi : DifferentiableAt ℝ psi x) (u : Spin) :
    covDeriv Lam (fun y => f y • psi y) x u
      = (fderiv ℝ f x u) • psi x + f x • covDeriv Lam psi x u := by
  have hd : HasFDerivAt (fun y => f y • psi y)
      (f x • fderiv ℝ psi x + (fderiv ℝ f x).smulRight (psi x)) x :=
    hf.hasFDerivAt.smul hpsi.hasFDerivAt
  simp only [covDeriv, hd.fderiv, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_add]
  abel

/-- Additivity in the field. -/
theorem covDeriv_add_field (Lam : Spin → Spin → (M →L[ℝ] M)) {psi phi : Spin → M} {x : Spin}
    (hpsi : DifferentiableAt ℝ psi x) (hphi : DifferentiableAt ℝ phi x) (u : Spin) :
    covDeriv Lam (fun y => psi y + phi y) x u = covDeriv Lam psi x u + covDeriv Lam phi x u := by
  simp only [covDeriv, fderiv_fun_add hpsi hphi, add_apply, map_add]
  abel

/-- The Koszul axioms for a candidate covariant derivative on the trivial bundle
`Spin × M`, stated for the class of `C^∞` fields:

* real linearity in the direction (tensoriality);
* additivity in the field;
* the scalar Leibniz rule. -/
structure IsKoszulConn (D : (Spin → M) → Spin → Spin → M) : Prop where
  dirLinear : ∀ psi : Spin → M, ContDiff ℝ ∞ psi → ∀ x, IsLinearMap ℝ (fun u => D psi x u)
  addField : ∀ psi phi : Spin → M, ContDiff ℝ ∞ psi → ContDiff ℝ ∞ phi → ∀ x u,
    D (fun y => psi y + phi y) x u = D psi x u + D phi x u
  leibniz : ∀ (f : Spin → ℝ) (psi : Spin → M), ContDiff ℝ ∞ f → ContDiff ℝ ∞ psi → ∀ x u,
    D (fun y => f y • psi y) x u = (fderiv ℝ f x u) • psi x + f x • D psi x u

/-- **B (classification).**  A direction-linear Task-16 compensator gives a genuine Koszul
connection on the trivial bundle. -/
theorem covDeriv_isKoszulConn {Lam : Spin → Spin → (M →L[ℝ] M)} (h : DirLinear Lam) :
    IsKoszulConn (covDeriv Lam) where
  dirLinear := fun psi _ x => covDeriv_dirLinearAt (h x) psi
  addField := fun psi phi hpsi hphi x u =>
    covDeriv_add_field Lam ((hpsi.differentiable (by simp)).differentiableAt)
      ((hphi.differentiable (by simp)).differentiableAt) u
  leibniz := fun f psi hf hpsi x u =>
    covDeriv_leibniz Lam ((hf.differentiable (by simp)).differentiableAt)
      ((hpsi.differentiable (by simp)).differentiableAt) u

/-- **B (sharpness).**  Conversely, if the Task-16 compensated derivative satisfies the
Koszul axioms then the compensator is direction linear.  Hence, inside the Task-16 ansatz,
*direction linearity is exactly the connection property*: the Leibniz rule and additivity
carry no extra information, and nothing beyond direction linearity is required. -/
theorem dirLinear_iff_isKoszulConn {Lam : Spin → Spin → (M →L[ℝ] M)} :
    DirLinear Lam ↔ IsKoszulConn (covDeriv Lam) :=
  ⟨covDeriv_isKoszulConn, fun h x => dirLinearAt_of_covDeriv_smooth
    fun psi hpsi => h.dirLinear psi hpsi x⟩

/-! ## Part D. The Task-16 gauge transform preserves the connection class -/

/-- **D.1.**  If `Λ x ·` is direction linear then so is `gaugeT J θ Λ x ·`.  The Task-16
covariance theorem `Task16.gauge_restores_covariance` therefore holds *inside* the connection
class, not merely in the huge compensator class. -/
theorem dirLinear_gaugeT (J : M →L[ℝ] M) (th : Spin → ℝ) {Lam : Spin → Spin → (M →L[ℝ] M)}
    (h : DirLinear Lam) : DirLinear (gaugeT J th Lam) := by
  intro x
  constructor
  · intro u v
    simp only [gaugeT, (h x).map_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, map_add, add_smul]
    abel
  · intro c u
    simp only [gaugeT, (h x).map_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul,
      mul_smul, smul_sub]

/-- Smoothness in the base point of the phase operator field. -/
theorem contDiff_phaseOpField {J : M →L[ℝ] M} {th : Spin → ℝ} (hth : ContDiff ℝ ∞ th) :
    ContDiff ℝ ∞ (fun y => phaseOp J (th y)) := by
  have h1 : ContDiff ℝ ∞ (fun y : Spin => Real.cos (th y) • ContinuousLinearMap.id ℝ M) :=
    (Real.contDiff_cos.comp hth).smul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun y : Spin => Real.sin (th y) • J) :=
    (Real.contDiff_sin.comp hth).smul contDiff_const
  simpa [phaseOp] using h1.add h2

/-- **D.2 (regularity preservation).**  If the compensator is smooth in the base point in
each fixed direction and the phase function is `C^∞`, then the gauge-transformed compensator
is again smooth in the base point.  This is what makes the curvature step below available
inside the transformed class. -/
theorem gaugeT_contDiff {J : M →L[ℝ] M} {th : Spin → ℝ} (hth : ContDiff ℝ ∞ th)
    {Lam : Spin → Spin → (M →L[ℝ] M)} (u : Spin)
    (hLam : ContDiff ℝ ∞ (fun y => Lam y u)) :
    ContDiff ℝ ∞ (fun y => gaugeT J th Lam y u) := by
  have hP : ContDiff ℝ ∞ (fun y : Spin => phaseOp J (th y)) := contDiff_phaseOpField hth
  have hQ : ContDiff ℝ ∞ (fun y : Spin => phaseOp J (-(th y))) :=
    contDiff_phaseOpField hth.neg
  have hcomp : ContDiff ℝ ∞ (fun y : Spin =>
      (phaseOp J (th y)).comp ((Lam y u).comp (phaseOp J (-(th y))))) :=
    hP.clm_comp (hLam.clm_comp hQ)
  have hdth : ContDiff ℝ ∞ (fun y : Spin => fderiv ℝ th y) := hth.fderiv_right (by simp)
  have hscal : ContDiff ℝ ∞ (fun y : Spin => (fderiv ℝ th y) u) :=
    hdth.clm_apply contDiff_const
  simpa [gaugeT] using hcomp.sub (hscal.smul contDiff_const)

/-! ## The arrow is genuinely additional

Task-16 covariance holds for *every* compensator (`Task16.gauge_restores_covariance`).  The
following witness shows that it therefore does **not** imply direction linearity: the arrow

```
transforming comparison data  →  connection structure
```

requires the tensoriality condition as a genuinely additional input. -/

/-- A compensator which is not direction linear: `Λ x u = 0` for `u = 0` and the identity
otherwise. -/
def stepConn : Spin → Spin → (M →L[ℝ] M) :=
  fun _ u => if u = 0 then 0 else ContinuousLinearMap.id ℝ M

theorem sOne_ne_zero : (sOne : Spin) ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp [sOne] at this

theorem stepConn_not_dirLinear {v : M} (hv : v ≠ 0) : ¬ DirLinear (stepConn (M := M)) := by
  intro h
  have h2 := (h 0).map_smul (2 : ℝ) sOne
  have hne : (2 : ℝ) • (sOne : Spin) ≠ 0 :=
    smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) sOne_ne_zero
  simp only [stepConn] at h2
  rw [ite_eq_right hne, ite_eq_right sOne_ne_zero] at h2
  have h3 := congrArg (fun T : M →L[ℝ] M => T v) h2
  simp only [ContinuousLinearMap.id_apply, smul_apply] at h3
  have : v = 0 := by
    have h4 : (2 : ℝ) • v - v = 0 := by rw [← h3]; abel
    simpa [two_smul] using h4
  exact hv this

/-- **The tensoriality requirement is not implied by local phase covariance.**  There is a
compensator which satisfies the Task-16 covariance requirement (with its transform) and is
not direction linear.  Hence "connection structure" is a strictly stronger status than
"transforming comparison data". -/
theorem covariance_does_not_force_direction_linearity {J : M →L[ℝ] M}
    (hJ : ∀ w : M, J (J w) = -w) {v : M} (hv : v ≠ 0) :
    ∃ Lam : Spin → Spin → (M →L[ℝ] M),
      (∀ (th : Spin → ℝ) (psi : Spin → M) (x u : Spin), DifferentiableAt ℝ th x →
          DifferentiableAt ℝ psi x →
          covDeriv (gaugeT J th Lam) (fun y => phaseOp J (th y) (psi y)) x u
            = phaseOp J (th x) (covDeriv Lam psi x u))
        ∧ ¬ DirLinear Lam :=
  ⟨stepConn, fun _ _ _ u hth hpsi => gauge_restores_covariance hJ hth hpsi _ u,
    stepConn_not_dirLinear hv⟩

end Abstract

end Task18
