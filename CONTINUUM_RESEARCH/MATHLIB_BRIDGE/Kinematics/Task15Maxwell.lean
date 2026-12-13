import Kinematics.CompatibilityImports
import Kinematics.Task15Hodge2Form

/-!
# Task 15, Stage III : Maxwell-type structural audit

The two equations

```
dF = 0        d⋆F = 0
```

are studied here **purely as equations for a smooth 2-form on the carrier**.  No
electromagnetic interpretation is attached, and none is proved.

Results.

* `dF_zero_of_exact` (Stage III.1) : if `F = dA` for a smooth potential `A`, then `dF = 0`.
  This is a consequence of `d² = 0` and *nothing else*.  It is sharply distinct from
  postulating `dF = 0` for an arbitrary `F`.
* `gauge_redundancy` (Stage III.2, proved in `Task15Forms`) : `d(A + dχ) = dA`.  Again a
  consequence of `d² = 0` alone; at this stage it is a redundancy of the potential
  description, not a physical symmetry group.
* `second_equation_independent` (Stage III.3) : **the second equation does not follow.**
  There is an explicit smooth 2-form `F` which is *exact* (hence closed) and for which
  `d⋆F ≠ 0`.  Consequently `d⋆F = 0` is neither an identity nor a consequence of
  `F = dA`; it is genuinely additional data (dynamical input).  This is the falsification
  test required by the task, and it comes out negative for derivability.

The witness is
`F = x⁰ · (B♭1 ∧ B♭e₁)`, i.e. `linForm tCoord om0`, with potential `A = ((x⁰)²/2) · B♭e₁`;
here `x⁰ = B(1, x)` is the intrinsic time coordinate `tCoord`.
-/

noncomputable section

namespace Task15

open Task9 Task10
open scoped ContDiff

/-! ## Fields with a general smooth coefficient -/

/-- The `k`-form `x ↦ f(x) • w` for a smooth scalar `f` and a constant alternating form. -/
def scalForm {k : ℕ} (f : Spin → ℝ) (w : Spin [⋀^Fin k]→L[ℝ] ℝ) : Form k := fun x => f x • w

theorem scalForm_smooth {k : ℕ} {f : Spin → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : Spin [⋀^Fin k]→L[ℝ] ℝ) : IsSmoothForm (scalForm f w) := hf.smul contDiff_const

theorem extDeriv_scalForm {k : ℕ} {f : Spin → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : Spin [⋀^Fin k]→L[ℝ] ℝ) (x : Spin) (v : Fin (k + 1) → Spin) :
    _root_.extDeriv (scalForm f w) x v
      = ∑ i, (-1) ^ i.val • (fderiv ℝ f x (v i) * w (i.removeNth v)) := by
  rw [extDeriv_apply ((scalForm_smooth hf w).differentiableAt x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hfun : (fun y => scalForm f w y (i.removeNth v)) = fun y => f y * w (i.removeNth v) := rfl
  rw [hfun, fderiv_mul_const (hf.differentiable (by simp)).differentiableAt _]
  simp
  ring

/-! ## Stage III.1 : the first equation -/

/-- **If `F = dA`, then `dF = 0`.**  Restatement of `Task15.extDeriv_potential` in the form
used by the audit table. -/
theorem dF_zero_of_exact {A : Form 1} (hA : IsSmoothForm A) :
    _root_.extDeriv (_root_.extDeriv A) = 0 := dd_eq_zero hA

/-! ## Stage III.3 : the explicit witness -/

/-- The intrinsic time coordinate `x ↦ B(1, x)`, as a continuous linear functional. -/
def tCoord : Spin →L[ℝ] ℝ := Bflat sOne

/-- The constant 2-form `B♭1 ∧ B♭e₁`. -/
def om0 : Spin [⋀^Fin 2]→L[ℝ] ℝ := musAlt2 sOne (bvec 0)

/-- The witness 2-form `F = x⁰ · (B♭1 ∧ B♭e₁)`. -/
def Fex : Form 2 := linForm tCoord om0

theorem Fex_smooth : IsSmoothForm Fex := linForm_smooth _ _

/-- The constant 1-form `B♭e₁`. -/
def alpha1 : Spin [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Spin ℝ 0 (Bflat (bvec 0))

/-- The potential `A = ((x⁰)² / 2) · B♭e₁`. -/
def Aex : Form 1 := scalForm (fun x => (tCoord x) ^ 2 / 2) alpha1

theorem quad_contDiff : ContDiff ℝ ∞ (fun x : Spin => (tCoord x) ^ 2 / 2) :=
  (tCoord.contDiff.pow 2).div_const 2

theorem Aex_smooth : IsSmoothForm Aex := scalForm_smooth quad_contDiff _

theorem fderiv_quad (x : Spin) :
    fderiv ℝ (fun y : Spin => (tCoord y) ^ 2 / 2) x = (tCoord x) • tCoord := by
  have h1 : HasFDerivAt (fun y : Spin => (tCoord y) ^ 2) ((2 * tCoord x) • tCoord) x := by
    simpa using (tCoord.hasFDerivAt (x := x)).pow 2
  have h2 := h1.mul_const (2 : ℝ)⁻¹
  have hcoe : (2 : ℝ)⁻¹ • ((2 * tCoord x) • tCoord) = (tCoord x) • tCoord := by
    rw [smul_smul]; congr 1; ring
  have hfun : (fun y : Spin => (tCoord y) ^ 2 * (2 : ℝ)⁻¹) = fun y => (tCoord y) ^ 2 / 2 := by
    funext y; ring
  rw [hcoe, hfun] at h2
  exact h2.fderiv

/-- **The witness is exact**: `F = dA`. -/
theorem Fex_eq_extDeriv_Aex : Fex = _root_.extDeriv Aex := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Aex, extDeriv_scalForm quad_contDiff, Fin.sum_univ_two, fderiv_quad]
  simp [Fex, linForm, om0, tCoord, alpha1, Fin.removeNth, Fin.tail, Fin.succAbove]
  ring

/-- **The witness is closed** (also immediate from exactness, but proved directly here). -/
theorem extDeriv_Fex : _root_.extDeriv Fex = 0 := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Fex, extDeriv_linForm, Fin.sum_univ_three]
  simp [om0, tCoord, Fin.removeNth, Fin.tail, Fin.succAbove, Fin.lt_def]
  ring

/-- The pointwise Hodge dual of the witness. -/
theorem starForm_om0 : starForm om0 = -musAlt2 (bvec 1) (bvec 2) := by
  have h : om0 = mus (wedge sOne (bvec 0)) := (mus_wedge _ _).symm
  rw [h, starForm_mus, hodgeStar_wedge, hodgeFun_one_bvec0, map_neg, mus_wedge]

theorem star_Fex : (fun x => starForm (Fex x)) = linForm tCoord (-musAlt2 (bvec 1) (bvec 2)) := by
  funext x
  rw [Fex, linForm, map_smul, starForm_om0, linForm]

/-- **Stage III.3, the obstruction.**  `d⋆F ≠ 0` for the witness. -/
theorem extDeriv_star_Fex_ne_zero : _root_.extDeriv (fun x => starForm (Fex x)) ≠ 0 := by
  intro h
  rw [star_Fex, funext_iff] at h
  have hval := congrArg (fun psi : Spin [⋀^Fin 3]→L[ℝ] ℝ => psi ![sOne, bvec 1, bvec 2]) (h 0)
  rw [extDeriv_linForm, Fin.sum_univ_three] at hval
  simp [tCoord, Fin.removeNth, Fin.succAbove, Fin.lt_def, BS_bvec_bvec] at hval

/-- **Stage III main audit result.**  There is a smooth 2-form on the carrier which admits a
smooth potential (hence is closed) and nevertheless violates `d⋆F = 0`.  Therefore the second
Maxwell-type equation is *not* an identity, *not* a consequence of `F = dA`, and *not* a
consequence of `dF = 0`: it is genuinely additional input. -/
theorem second_equation_independent :
    ∃ (F : Form 2) (A : Form 1), IsSmoothForm F ∧ IsSmoothForm A ∧ F = _root_.extDeriv A ∧
      _root_.extDeriv F = 0 ∧ _root_.extDeriv (fun x => starForm (F x)) ≠ 0 :=
  ⟨Fex, Aex, Fex_smooth, Aex_smooth, Fex_eq_extDeriv_Aex, extDeriv_Fex,
    extDeriv_star_Fex_ne_zero⟩

end Task15
