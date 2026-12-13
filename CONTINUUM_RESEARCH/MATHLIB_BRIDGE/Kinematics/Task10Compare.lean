import Kinematics.CompatibilityImports
import Kinematics.Task10Base

/-!
# Task 10, Part A4 : comparison of the intrinsic `G_L` with the Task-8 group

This file contains **no intrinsic definition**.  It transports the intrinsic Task-10 group
`Task10.GLor` of `Task10Base` across the Task-9 Jordan isomorphism `Task9.toHerm`
(`𝒮 ≅ Herm₂(ℂ)`) and identifies it with the Task-8 intrinsic group
`Task8.JordanConeAut`, hence — by the frozen Task-9 classification — with `SO⁺(1,3)`.

Status of every result here: `STANDARD_IDENTIFICATION` (or transport of one).
-/

noncomputable section

open Task9 Herm2

namespace Task10

/-! ## Transport of linear automorphisms across `toHerm` -/

/-- Conjugation by the Task-9 isomorphism `toHerm : 𝒮 ≃ₗ Herm`, as a group isomorphism of the
automorphism groups. -/
def spinHermConj : (Spin ≃ₗ[ℝ] Spin) ≃* (Herm ≃ₗ[ℝ] Herm) where
  toFun F := toHerm.symm.trans (F.trans toHerm)
  invFun G := toHerm.trans (G.trans toHerm.symm)
  left_inv F := by
    refine LinearEquiv.ext fun x => ?_
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  right_inv G := by
    refine LinearEquiv.ext fun H => ?_
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  map_mul' F G := by
    refine LinearEquiv.ext fun H => ?_
    show toHerm (F (G (toHerm.symm H))) = toHerm (F (toHerm.symm (toHerm (G (toHerm.symm H)))))
    rw [toHerm.symm_apply_apply]

@[simp] theorem spinHermConj_apply (F : Spin ≃ₗ[ℝ] Spin) (H : Herm) :
    spinHermConj F H = toHerm (F (toHerm.symm H)) := rfl

theorem NS_symm_apply (H : Herm) : NS (toHerm.symm H) = Task8.Nintr H := by
  have := toHerm_Nintr (toHerm.symm H)
  rw [toHerm.apply_symm_apply] at this
  exact this.symm

theorem coneS_symm_apply (H : Herm) : toHerm.symm H ∈ ConeS ↔ H ∈ Task8.ConeJ := by
  have := toHerm_coneS (toHerm.symm H)
  rwa [toHerm.apply_symm_apply] at this

/-- Determinant is preserved by the transport. -/
theorem det_spinHermConj (F : Spin ≃ₗ[ℝ] Spin) :
    LinearMap.det ((spinHermConj F : Herm ≃ₗ[ℝ] Herm) : Herm →ₗ[ℝ] Herm)
      = LinearMap.det (F : Spin →ₗ[ℝ] Spin) := by
  have h : ((spinHermConj F : Herm ≃ₗ[ℝ] Herm) : Herm →ₗ[ℝ] Herm)
      = (toHerm : Spin →ₗ[ℝ] Herm) ∘ₗ (F : Spin →ₗ[ℝ] Spin)
        ∘ₗ ((toHerm.symm : Herm ≃ₗ[ℝ] Spin) : Herm →ₗ[ℝ] Spin) := by
    apply LinearMap.ext; intro H; rfl
  rw [h, LinearMap.det_conj]

/-- **A4.**  The intrinsic Task-10 norm/cone conditions on `𝒮` correspond exactly to the
intrinsic Task-8 norm/cone conditions on `Herm₂(ℂ)`. -/
theorem isGLorWide_iff (F : Spin ≃ₗ[ℝ] Spin) :
    IsGLorWide F ↔ Task8.IsJordanConeAutWide (spinHermConj F) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun H => ?_, fun H => ?_⟩
    · rw [spinHermConj_apply, toHerm_Nintr, h1, NS_symm_apply]
    · rw [spinHermConj_apply, ← toHerm_coneS, ← h2, coneS_symm_apply]
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := h1 (toHerm x)
      rw [spinHermConj_apply, toHerm.symm_apply_apply, toHerm_Nintr, toHerm_Nintr] at this
      exact this
    · have := h2 (toHerm x)
      rw [spinHermConj_apply, toHerm.symm_apply_apply, ← toHerm_coneS, ← toHerm_coneS] at this
      exact this

theorem isGLor_iff (F : Spin ≃ₗ[ℝ] Spin) :
    IsGLor F ↔ Task8.IsJordanConeAut (spinHermConj F) := by
  rw [IsGLor, Task8.IsJordanConeAut, isGLorWide_iff, det_spinHermConj]

/-- **A4 (transport).**  The intrinsic Task-10 group on the real spin factor is isomorphic to
the intrinsic Task-8 group on the Hermitian carrier. -/
def glorMulEquivJordanConeAut : GLor ≃* Task8.JordanConeAut where
  toFun F := ⟨spinHermConj (F : Spin ≃ₗ[ℝ] Spin), (isGLor_iff _).1 F.2⟩
  invFun G := ⟨spinHermConj.symm (G : Herm ≃ₗ[ℝ] Herm), by
    refine (isGLor_iff _).2 ?_
    rw [spinHermConj.apply_symm_apply]
    exact G.2⟩
  left_inv F := by
    apply Subtype.ext
    exact spinHermConj.symm_apply_apply _
  right_inv G := by
    apply Subtype.ext
    exact spinHermConj.apply_symm_apply _
  map_mul' F G := by
    apply Subtype.ext
    exact map_mul spinHermConj _ _

/-- **A4 (STANDARD_IDENTIFICATION).**  The intrinsic Task-10 group `G_L` is isomorphic to the
proper orthochronous Lorentz group `SO⁺(1,3)`. -/
def glorMulEquivSO13Plus : GLor ≃* Mink4.SO13Plus :=
  glorMulEquivJordanConeAut.trans Task9.frozen_jordanConeAut_SO13Plus

/-- **A4 (transport of the Task-9 orientation dichotomy).**  A norm/cone preserving
automorphism of the spin factor has determinant `±1`. -/
theorem det_sq_of_GLorWide {F : Spin ≃ₗ[ℝ] Spin} (hF : IsGLorWide F) :
    (LinearMap.det (F : Spin →ₗ[ℝ] Spin)) ^ 2 = 1 := by
  have h : spinHermConj F ∈ Task8.JordanConeAutWide := (isGLorWide_iff F).1 hF
  have := Task9.det_sq_of_wide h
  rwa [det_spinHermConj] at this

/-- **A4 (consequence).**  A norm/cone preserving automorphism which is a *square* in the
wide group is automatically proper.  This is the tool that lets Branch 3 exhibit explicit
elements of `G_L` without computing a `4 × 4` determinant. -/
theorem isGLor_of_sq {F G : Spin ≃ₗ[ℝ] Spin} (hG : IsGLorWide G) (hFG : F = G * G) :
    IsGLor F := by
  have hF : IsGLorWide F := by
    rw [hFG]; exact GLorWide.mul_mem hG hG
  refine ⟨hF, ?_⟩
  have hcomp : ((F : Spin ≃ₗ[ℝ] Spin) : Spin →ₗ[ℝ] Spin)
      = (G : Spin →ₗ[ℝ] Spin) ∘ₗ (G : Spin →ₗ[ℝ] Spin) := by
    rw [hFG]; rfl
  rw [hcomp, LinearMap.det_comp]
  have := det_sq_of_GLorWide hG
  nlinarith [this]

end Task10
