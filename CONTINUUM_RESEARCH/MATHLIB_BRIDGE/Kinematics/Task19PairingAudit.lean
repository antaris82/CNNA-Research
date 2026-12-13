import Kinematics.CompatibilityImports
import Kinematics.Task18FieldBridge

/-!
# Task 19, Part 1 : the audit of the module carrying the Task-18 phase connection

The Task-16/Task-18 covariant derivative is stated for an *arbitrary* real normed module `M`
carrying a square-`(-1)` operator `J`.  The only place where the cumulative development
supplies a concrete such pair is the 2-form sector of Task 15 (Task-18, Part L):

```
M = Spin [⋀^Fin 2]→L[ℝ] ℝ        (`TwoForm`)
J = Task18.starFormL              (the musically transported frozen Hodge operator)
```

This module audits exactly which structure that carrier already has.

* **Dimension.**  `frameEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] TwoForm` is assembled from the frozen
  `Task10.zmap` and the Task-15 musical map `Task15.mus`; hence `finrank_TwoForm : finrank ℝ
  TwoForm = 6`.  The carrier is *three* complex dimensional for `J = starFormL`, not one.

* **Canonical pairing.**  `gForm φ ψ := Task15.toDual φ (musEquiv.symm ψ)` is the pairing
  induced by the frozen Lorentz form `B` alone: it is the evaluation of a 2-form against the
  bivector musically associated with another 2-form.  No new datum is introduced.  In the
  frame coordinates it is `diag(-1,-1,-1,+1,+1,+1)` (`gForm_frame`), i.e. the signature-(3,3)
  induced Lorentz form on 2-forms.  It is symmetric and nondegenerate.

* **`J` versus the canonical pairing.**  `starFormL` is `gForm`-*self-adjoint*
  (`starFormL_selfAdj_gForm`), **not** `gForm`-skew.  This is the decisive structural fact
  used in Part 4.

* **A Euclidean comparison pairing.**  `eForm` is the frame-diagonal positive definite form.
  It is *not* canonical: it depends on the choice of the frame `sOne, bvec 0, bvec 1, bvec 2`
  (equivalently on a choice of time direction), so it is classified COMPARISON_ASSISTED.  For
  it, `starFormL` *is* skew (`starFormL_skew_eForm`).
-/

noncomputable section

namespace Task19

open Task9 Task10 Task15 Task16 Task18
open Module

/-- The carrier of the Task-18 phase connection that the project actually supplies:
alternating real 2-forms on the frozen carrier `𝒮`. -/
abbrev TwoForm : Type := Spin [⋀^Fin 2]→L[ℝ] ℝ

/-! ## 1. Frame coordinates on the carrier -/

/-- The frame parameterisation `ℝ⁶ → Λ²𝒮*`, the composite of the frozen `zmap` with the
Task-15 musical map. -/
def frameMap : (Fin 6 → ℝ) →ₗ[ℝ] TwoForm := mus.comp zmap

@[simp] theorem frameMap_apply (c : Fin 6 → ℝ) : frameMap c = mus (zmap c) := rfl

theorem frameCoord_frameMap (c : Fin 6 → ℝ) : frameCoord (frameMap c) = c := by
  funext i
  fin_cases i <;>
    simp [frameCoord, mus_zmap_val_0, mus_zmap_val_1, mus_zmap_val_2, mus_zmap_val_3,
      mus_zmap_val_4, mus_zmap_val_5]

theorem frameMap_injective : Function.Injective frameMap := by
  intro c d h
  rw [← frameCoord_frameMap c, ← frameCoord_frameMap d, h]

theorem frameMap_surjective : Function.Surjective frameMap := by
  intro psi
  obtain ⟨z, rfl⟩ := mus_surjective psi
  obtain ⟨c, rfl⟩ := zmap_surjective z
  exact ⟨c, rfl⟩

/-- The frame isomorphism `ℝ⁶ ≅ Λ²𝒮*`. -/
def frameEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] TwoForm :=
  LinearEquiv.ofBijective frameMap ⟨frameMap_injective, frameMap_surjective⟩

@[simp] theorem frameEquiv_apply (c : Fin 6 → ℝ) : frameEquiv c = frameMap c := rfl

/-- **Dimension of the actual Task-18 carrier.**  It is real six dimensional, hence
*three* complex dimensional for the complex structure `starFormL`. -/
theorem finrank_TwoForm : finrank ℝ TwoForm = 6 := by
  rw [← frameEquiv.finrank_eq]
  simp

/-- `frameCoord` as a linear map. -/
def frameCoordLin : TwoForm →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := frameCoord
  map_add' := by intro a b; funext i; fin_cases i <;> simp [frameCoord]
  map_smul' := by intro r a; funext i; fin_cases i <;> simp [frameCoord]

@[simp] theorem frameCoordLin_apply (psi : TwoForm) : frameCoordLin psi = frameCoord psi := rfl

theorem frameMap_frameCoord (psi : TwoForm) : frameMap (frameCoord psi) = psi := by
  obtain ⟨c, rfl⟩ := frameMap_surjective psi
  rw [frameCoord_frameMap]

/-! ## 2. The complex structure in frame coordinates -/

/-- The Task-18 complex structure acts on frame coordinates by the frozen `hodgeCoord`. -/
theorem starFormL_frameMap (c : Fin 6 → ℝ) :
    starFormL (frameMap c) = frameMap (hodgeCoord c) := by
  simp only [frameMap_apply, starFormL_apply, starForm_mus, hodgeStar_zmap]

/-! ## 3. The canonical pairing induced by `B` -/

/-- **The canonical pairing on the 2-form sector.**  `gForm φ ψ` evaluates the 2-form `φ` on
the bivector musically associated with `ψ`.  Only the frozen Lorentz form `B` (through
`musEquiv`) and the canonical evaluation `toDual` enter; no new structure is introduced. -/
def gForm (phi psi : TwoForm) : ℝ := toDual phi (musEquiv.symm psi)

theorem toDual_add (phi psi : TwoForm) : toDual (phi + psi) = toDual phi + toDual psi := by
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := zmap_surjective z
  rw [zmap_apply_eq]
  simp only [map_add, map_smul, map_neg, toDual_wedge, smul_eq_mul,
    LinearMap.add_apply, ContinuousAlternatingMap.add_apply]

theorem toDual_smul (r : ℝ) (phi : TwoForm) : toDual (r • phi) = r • toDual phi := by
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := zmap_surjective z
  rw [zmap_apply_eq]
  simp only [map_add, map_smul, map_neg, toDual_wedge, smul_eq_mul,
    LinearMap.smul_apply, ContinuousAlternatingMap.smul_apply]

/-- The coordinate form of the canonical pairing: `diag(-1,-1,-1,+1,+1,+1)`, i.e. the induced
Lorentz form of signature (3,3) on 2-forms. -/
theorem gForm_frame (c d : Fin 6 → ℝ) :
    gForm (frameMap c) (frameMap d)
      = -(c 0 * d 0) - c 1 * d 1 - c 2 * d 2 + c 3 * d 3 + c 4 * d 4 + c 5 * d 5 := by
  have hsymm : musEquiv.symm (frameMap d) = zmap d := by
    simp [frameMap]
  rw [gForm, hsymm, zmap_apply_eq]
  simp only [map_add, map_smul, map_neg, toDual_wedge, smul_eq_mul, frameMap_apply,
    mus_zmap_val_0, mus_zmap_val_1, mus_zmap_val_2, mus_zmap_val_3, mus_zmap_val_4,
    mus_zmap_val_5]
  ring

theorem gForm_symm (phi psi : TwoForm) : gForm phi psi = gForm psi phi := by
  obtain ⟨c, rfl⟩ := frameMap_surjective phi
  obtain ⟨d, rfl⟩ := frameMap_surjective psi
  rw [gForm_frame, gForm_frame]
  ring

/-- The canonical pairing is nondegenerate. -/
theorem gForm_nondeg {psi : TwoForm} (h : ∀ phi : TwoForm, gForm phi psi = 0) : psi = 0 := by
  obtain ⟨d, rfl⟩ := frameMap_surjective psi
  have hd : d = 0 := by
    funext i
    have := fun c => (gForm_frame c d).symm.trans (h (frameMap c))
    fin_cases i
    · have h0 := this (Pi.single 0 1)
      simpa [Pi.single_apply] using h0
    · have h1 := this (Pi.single 1 1)
      simpa [Pi.single_apply] using h1
    · have h2 := this (Pi.single 2 1)
      simpa [Pi.single_apply] using h2
    · have h3 := this (Pi.single 3 1)
      simpa [Pi.single_apply] using h3
    · have h4 := this (Pi.single 4 1)
      simpa [Pi.single_apply] using h4
    · have h5 := this (Pi.single 5 1)
      simpa [Pi.single_apply] using h5
  rw [hd, map_zero]

/-- **The decisive structural fact.**  With respect to the canonical pairing the complex
structure `starFormL` is *self-adjoint*, not skew. -/
theorem starFormL_selfAdj_gForm (phi psi : TwoForm) :
    gForm (starFormL phi) psi = gForm phi (starFormL psi) := by
  obtain ⟨c, rfl⟩ := frameMap_surjective phi
  obtain ⟨d, rfl⟩ := frameMap_surjective psi
  rw [starFormL_frameMap, starFormL_frameMap, gForm_frame, gForm_frame]
  simp only [hodgeCoord_0, hodgeCoord_1, hodgeCoord_2, hodgeCoord_3, hodgeCoord_4,
    hodgeCoord_5]
  ring

/-! ### The canonical pairing as a bounded bilinear map -/

/-- The canonical pairing, linear in the second slot. -/
def gFormRight (phi : TwoForm) : TwoForm →ₗ[ℝ] ℝ :=
  (toDual phi).comp musEquiv.symm.toLinearMap

@[simp] theorem gFormRight_apply (phi psi : TwoForm) : gFormRight phi psi = gForm phi psi := rfl

/-- The canonical pairing as a continuous bilinear map (continuity is automatic, the carrier
being finite dimensional). -/
def gFormL : TwoForm →L[ℝ] TwoForm →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun phi => LinearMap.toContinuousLinearMap (gFormRight phi)
      map_add' := by
        intro a b
        ext z
        simp [gFormRight, toDual_add]
      map_smul' := by
        intro r a
        ext z
        simp [gFormRight, toDual_smul] }

@[simp] theorem gFormL_apply (phi psi : TwoForm) : gFormL phi psi = gForm phi psi := rfl

/-! ## 4. The frame-diagonal Euclidean pairing (comparison-assisted) -/

/-- The frame-diagonal positive definite pairing.  It depends on the chosen frame, hence is
*not* canonical; it is recorded only for comparison. -/
def eForm (phi psi : TwoForm) : ℝ := ∑ i : Fin 6, frameCoord phi i * frameCoord psi i

theorem eForm_frame (c d : Fin 6 → ℝ) :
    eForm (frameMap c) (frameMap d)
      = c 0 * d 0 + c 1 * d 1 + c 2 * d 2 + c 3 * d 3 + c 4 * d 4 + c 5 * d 5 := by
  rw [eForm, frameCoord_frameMap, frameCoord_frameMap]
  simp [Fin.sum_univ_six]

theorem eForm_smul_left (a : ℝ) (phi psi : TwoForm) :
    eForm (a • phi) psi = a * eForm phi psi := by
  rw [eForm, eForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hco : frameCoord (a • phi) i = a * frameCoord phi i := by
    fin_cases i <;> simp [frameCoord]
  rw [hco]; ring

theorem eForm_smul_right (a : ℝ) (phi psi : TwoForm) :
    eForm phi (a • psi) = a * eForm phi psi := by
  rw [eForm, eForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hco : frameCoord (a • psi) i = a * frameCoord psi i := by
    fin_cases i <;> simp [frameCoord]
  rw [hco]; ring

theorem eForm_symm (phi psi : TwoForm) : eForm phi psi = eForm psi phi := by
  obtain ⟨c, rfl⟩ := frameMap_surjective phi
  obtain ⟨d, rfl⟩ := frameMap_surjective psi
  rw [eForm_frame, eForm_frame]; ring

/-- For the frame Euclidean pairing the complex structure *is* skew. -/
theorem starFormL_skew_eForm (phi psi : TwoForm) :
    eForm (starFormL phi) psi + eForm phi (starFormL psi) = 0 := by
  obtain ⟨c, rfl⟩ := frameMap_surjective phi
  obtain ⟨d, rfl⟩ := frameMap_surjective psi
  rw [starFormL_frameMap, starFormL_frameMap, eForm_frame, eForm_frame]
  simp only [hodgeCoord_0, hodgeCoord_1, hodgeCoord_2, hodgeCoord_3, hodgeCoord_4,
    hodgeCoord_5]
  ring

end Task19
