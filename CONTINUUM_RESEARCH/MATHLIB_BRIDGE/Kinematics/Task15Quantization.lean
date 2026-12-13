import Kinematics.CompatibilityImports
import Kinematics.Task15Phase

/-!
# Task 15, Stages VIII and X : coupling accessibility and the quantization boundary

This module records the two *negative* structural facts that terminate the corresponding
branches.  Neither branch is completed: both are frozen at the obstruction, as required.

## Stage VIII — the coupling coefficient

`coupling_absorb` : a coupling coefficient multiplying a connection-like 1-form can be
absorbed into the normalization of that 1-form.  Consequently, in the absence of an
independent normalization of the 1-form (and there is none in the frozen baseline, which has
no scale — `Task15.dilation_changes_norm`), only the *vanishing or non-vanishing* of the
coefficient is meaningful; its numerical value is not determined by anything upstream.

## Stage X — complex structures are not unique

The instruction "do not assume that two objects satisfying `J² = -1` are the same structure"
is made precise here.

* `conj_sq_neg_one` : conjugating a complex structure by *any* linear automorphism again
  gives a complex structure.  So on a fixed real vector space the complex structures form a
  large family (an orbit of the general linear group), not a canonical object.
* `two_complex_structures_on_plane` : an explicit pair of distinct complex structures on
  `ℝ²`, exhibited as matrices.  This is the elementary witness that the family is genuinely
  bigger than one point.
* `hodgeStar_ne_neg` : already on the frozen bivector space the two orientations give two
  *distinct* complex structures `⋆ ≠ -⋆`.

Consequence for the quantization boundary: a derived `J` with `J² = -1` on the bivector
space (Hodge) or in the Clifford centre does **not** determine a positive/negative-frequency
splitting on a space of solutions of a field equation — the latter lives on a different
vector space, and even there the choice is an orbit, not a point.  The first genuinely new
datum on the way to a quantum theory is therefore recorded as `NEW_INPUT_REQUIRED`; see the
Task-15 report.
-/

noncomputable section

namespace Task15

open Task9 Task10

/-! ## Stage VIII : the coupling coefficient -/

/-- **Coupling absorption.**  The product `e · A` of a coupling coefficient with a
connection-like 1-form is unchanged by the simultaneous rescaling `e ↦ t·e`, `A ↦ t⁻¹·A`.
Without an independent normalization of `A` — and the frozen baseline provides none — the
numerical value of `e` carries no information; only `e = 0` versus `e ≠ 0` does. -/
theorem coupling_absorb {V : Type} [AddCommGroup V] [Module ℝ V] (e t : ℝ) (ht : t ≠ 0)
    (A : Spin → V) :
    (fun x => e • A x) = fun x => (t * e) • (t⁻¹ • A x) := by
  funext x
  rw [smul_smul]
  congr 1
  field_simp

/-! ## Stage X : nonuniqueness of complex structures -/

/-- Conjugating a complex structure by a linear automorphism yields a complex structure. -/
theorem conj_sq_neg_one {V : Type} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (hJ : ∀ v, J (J v) = -v) (S : V ≃ₗ[ℝ] V) (v : V) :
    (S.toLinearMap ∘ₗ J ∘ₗ S.symm.toLinearMap)
      ((S.toLinearMap ∘ₗ J ∘ₗ S.symm.toLinearMap) v) = -v := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hJ,
    map_neg, LinearEquiv.apply_symm_apply]

/-- **Two distinct complex structures on the plane.**  Both square to `-1`; they differ. -/
theorem two_complex_structures_on_plane :
    ∃ J K : Matrix (Fin 2) (Fin 2) ℝ, J * J = -1 ∧ K * K = -1 ∧ J ≠ K := by
  refine ⟨!![0, -1; 1, 0], !![0, -(1 / 2); 2, 0], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 1) 0
    norm_num at this

/-- The frame bivector `e₂ ∧ e₃` is nonzero. -/
theorem wedge_bvec12_ne_zero : wedge (bvec 1) (bvec 2) ≠ 0 := by
  intro h
  set c : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 1] with hc
  have hz : zmap c = wedge (bvec 1) (bvec 2) := by
    rw [zmap_apply_eq, hc]
    simp
  have h0 : zmap c = zmap 0 := by rw [hz, h, map_zero]
  have hzero := zmap_injective h0
  have h1 : c 5 = 0 := by rw [hzero]; rfl
  rw [hc] at h1
  simp at h1

/-- **The two orientations give two distinct complex structures already on `Λ²𝒮`.** -/
theorem hodgeStar_ne_neg : (hodgeStar : (⋀[ℝ]^2 Spin) →ₗ[ℝ] _) ≠ -hodgeStar := by
  intro h
  have hv := congrArg (fun T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin) => T (wedge sOne (bvec 0))) h
  simp only [LinearMap.neg_apply, hodgeStar_wedge, hodgeFun_one_bvec0] at hv
  rw [neg_neg] at hv
  have h4 : wedge (bvec 1) (bvec 2) + wedge (bvec 1) (bvec 2) = 0 := by
    nth_rewrite 1 [← hv]
    simp
  have h5 : (2 : ℝ) • wedge (bvec 1) (bvec 2) = 0 := by rw [two_smul]; exact h4
  rcases smul_eq_zero.mp h5 with h | h
  · norm_num at h
  · exact wedge_bvec12_ne_zero h

end Task15
