import Kinematics.CompatibilityImports
import Kinematics.Task19Centralizer

/-!
# Task 19, Part 3 : metric compatibility of a connection, and what it says about `Γ`

For a *constant* (i.e. `x`-independent) bounded pairing `h` on the fibre of the trivial
bundle, "the connection is compatible with `h`" is the Leibniz identity

```
u · h(ψ, φ) = h(∇_u ψ, φ) + h(ψ, ∇_u φ)                    (`MetricCompat`)
```

for all smooth fields `ψ, φ`.  Nothing is postulated about `Γ`: the pointwise algebraic
condition is *derived*.

`metricCompat_iff_skew` :

```
MetricCompat h Λ  ↔  ∀ x u, h(Λ(x,u) v, w) + h(v, Λ(x,u) w) = 0.
```

The forward direction tests the identity on constant fields (where the left-hand side
vanishes); the backward direction is the product rule for the bounded bilinear map `h`
together with the definition `∇_u ψ = dψ(u) + Λ(x,u) ψ`.  Both directions hold for an
arbitrary Task-16 compensator `Λ`; direction linearity is not needed.
-/

noncomputable section

namespace Task19

open Task9 Task10 Task15 Task16 Task18
open scoped ContDiff

section Abstract

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The product rule for a bounded bilinear pairing. -/
theorem fderiv_pairing (h : M →L[ℝ] M →L[ℝ] ℝ) {psi phi : Spin → M} {x : Spin}
    (hpsi : DifferentiableAt ℝ psi x) (hphi : DifferentiableAt ℝ phi x) (u : Spin) :
    fderiv ℝ (fun y => h (psi y) (phi y)) x u
      = h (fderiv ℝ psi x u) (phi x) + h (psi x) (fderiv ℝ phi x u) := by
  have hc : HasFDerivAt (fun y => h (psi y)) (h.comp (fderiv ℝ psi x)) x :=
    h.hasFDerivAt.comp x hpsi.hasFDerivAt
  have hd := hc.clm_apply hphi.hasFDerivAt
  rw [hd.fderiv]
  simp [add_comm]

/-- **Compatibility of a Task-16 comparison datum with a constant pairing.** -/
def MetricCompat (h : M →L[ℝ] M →L[ℝ] ℝ) (Lam : Spin → Spin → (M →L[ℝ] M)) : Prop :=
  ∀ (psi phi : Spin → M), ContDiff ℝ ∞ psi → ContDiff ℝ ∞ phi → ∀ x u : Spin,
    fderiv ℝ (fun y => h (psi y) (phi y)) x u
      = h (covDeriv Lam psi x u) (phi x) + h (psi x) (covDeriv Lam phi x u)

/-- **Part 3 (main equivalence).**  For a constant pairing on the trivial bundle, metric
compatibility of the corrected derivative is *equivalent* to pointwise skew-adjointness of
the connection coefficients.  The pointwise condition is derived, not inserted. -/
theorem metricCompat_iff_skew (h : M →L[ℝ] M →L[ℝ] ℝ)
    (Lam : Spin → Spin → (M →L[ℝ] M)) :
    MetricCompat h Lam ↔ ∀ x u : Spin, IsSkewAdj (fun v w => h v w) (Lam x u) := by
  constructor
  · intro hcomp x u v w
    have hzero : fderiv ℝ (fun _ : Spin => h v w) x u = 0 := by
      simp
    have := hcomp (fun _ => v) (fun _ => w) contDiff_const contDiff_const x u
    rw [hzero] at this
    simpa [covDeriv_const] using this.symm
  · intro hskew psi phi hpsi hphi x u
    have hdpsi : DifferentiableAt ℝ psi x := (hpsi.differentiable (by simp)).differentiableAt
    have hdphi : DifferentiableAt ℝ phi x := (hphi.differentiable (by simp)).differentiableAt
    have hprod := fderiv_pairing h hdpsi hdphi u
    have hs : h ((Lam x u) (psi x)) (phi x) + h (psi x) ((Lam x u) (phi x)) = 0 :=
      hskew x u (psi x) (phi x)
    rw [hprod, covDeriv, covDeriv]
    simp only [map_add, add_apply]
    linarith [hs]

/-- Scalar multiples of a metric-compatible datum are metric compatible: metric compatibility
constrains the *values* of `Γ` to a linear subspace of endomorphisms. -/
theorem isSkewAdj_smul_pairing (h : M →L[ℝ] M →L[ℝ] ℝ) {T : M →L[ℝ] M}
    (hT : IsSkewAdj (fun v w => h v w) T) (a : ℝ) :
    IsSkewAdj (fun v w => h v w) (a • T) := by
  intro v w
  have hT' : h (T v) w + h v (T w) = 0 := hT v w
  have e1 : h ((a • T) v) w = a * h (T v) w := by simp
  have e2 : h v ((a • T) w) = a * h v (T w) := by simp
  simp only [e1, e2, ← mul_add, hT', mul_zero]

end Abstract

end Task19
