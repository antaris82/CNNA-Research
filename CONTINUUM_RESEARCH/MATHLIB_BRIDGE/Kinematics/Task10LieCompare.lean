import Kinematics.CompatibilityImports
import Kinematics.Task10Lie
import Kinematics.Minkowski4

/-!
# Task 10, Branch 4 (part 3) : STANDARD IDENTIFICATION `𝔤_B ≅ 𝔰𝔬(1,3)`

This file is a **comparison** file.  It is allowed — and expected — to mention standard
targets (`Mink4.J4`, matrix Lie algebras).  Nothing in `Task10Bivector.lean` or
`Task10Lie.lean` depends on it.

The intrinsic object `𝔤_B` of `Task10Lie.lean` is transported through the Task-9 coordinate
equivalence `spinToVec : 𝒮 ≃ₗ ℝ⁴` and identified with the standard matrix Lie algebra
`𝔰𝔬(1,3) = {M : Mᵀ J + J M = 0}` for the standard Minkowski matrix `J = diag(1,-1,-1,-1)`.
-/

noncomputable section

namespace Task10

open Task9 Matrix

/-! ## The standard target -/

/-- STANDARD OBJECT: the matrix Lorentz Lie algebra `𝔰𝔬(1,3)`. -/
def so13Mat : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {M : Matrix (Fin 4) (Fin 4) ℝ | Mᵀ * Mink4.J4 + Mink4.J4 * M = 0}
  add_mem' := by
    intro M N hM hN
    show (M + N)ᵀ * Mink4.J4 + Mink4.J4 * (M + N) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    have hM' : Mᵀ * Mink4.J4 + Mink4.J4 * M = 0 := hM
    have hN' : Nᵀ * Mink4.J4 + Mink4.J4 * N = 0 := hN
    rw [show Mᵀ * Mink4.J4 + Nᵀ * Mink4.J4 + (Mink4.J4 * M + Mink4.J4 * N)
        = (Mᵀ * Mink4.J4 + Mink4.J4 * M) + (Nᵀ * Mink4.J4 + Mink4.J4 * N) by abel,
      hM', hN', add_zero]
  zero_mem' := by
    show (0 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * Mink4.J4 + Mink4.J4 * 0 = 0
    simp
  smul_mem' := by
    intro r M hM
    show (r • M)ᵀ * Mink4.J4 + Mink4.J4 * (r • M) = 0
    have hM' : Mᵀ * Mink4.J4 + Mink4.J4 * M = 0 := hM
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hM', smul_zero]

theorem mem_so13Mat {M : Matrix (Fin 4) (Fin 4) ℝ} :
    M ∈ so13Mat ↔ Mᵀ * Mink4.J4 + Mink4.J4 * M = 0 := Iff.rfl

/-! ## The Task-9 coordinate comparison of the intrinsic form -/

/-- The intrinsic polarized form is the standard Minkowski form in Task-9 coordinates. -/
theorem BS_eq_J4 (x y : Spin) :
    BS x y = spinToVec x ⬝ᵥ (Mink4.J4 *ᵥ spinToVec y) := by
  rw [BS_eq]
  simp [Mink4.J4, Matrix.mulVec, dotProduct, Matrix.diagonal, Fin.sum_univ_four, sip,
    spinToVec]
  ring

/-- Transport of endomorphisms to matrices through the Task-9 coordinates. -/
def endToMat : Module.End ℝ Spin ≃ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  (spinToVec.conj).trans LinearMap.toMatrix'

theorem endToMat_mulVec (A : Module.End ℝ Spin) (x : Spin) :
    endToMat A *ᵥ spinToVec x = spinToVec (A x) := by
  show LinearMap.toMatrix' (spinToVec.conj A) *ᵥ spinToVec x = _
  rw [LinearMap.toMatrix'_mulVec]
  show spinToVec (A (spinToVec.symm (spinToVec x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem endToMat_mul (A B : Module.End ℝ Spin) :
    endToMat (A * B) = endToMat A * endToMat B := by
  have h : ∀ v : Fin 4 → ℝ, endToMat (A * B) *ᵥ v = (endToMat A * endToMat B) *ᵥ v := by
    intro v
    obtain ⟨x, rfl⟩ : ∃ x : Spin, spinToVec x = v := ⟨spinToVec.symm v, by simp⟩
    rw [endToMat_mulVec, ← Matrix.mulVec_mulVec, endToMat_mulVec, endToMat_mulVec]
    rfl
  ext i j
  have := h (Pi.single j 1)
  have h2 := congrFun this i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq] using h2

/-! ## The identification -/

theorem matrix_eq_zero_of_dotProduct {S : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ v w : Fin 4 → ℝ, v ⬝ᵥ (S *ᵥ w) = 0) : S = 0 := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq] using this

theorem dotProduct_skew (M : Matrix (Fin 4) (Fin 4) ℝ) (v w : Fin 4 → ℝ) :
    v ⬝ᵥ ((Mᵀ * Mink4.J4 + Mink4.J4 * M) *ᵥ w)
      = (M *ᵥ v) ⬝ᵥ (Mink4.J4 *ᵥ w) + v ⬝ᵥ (Mink4.J4 *ᵥ (M *ᵥ w)) := by
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v Mᵀ, Matrix.vecMul_transpose]

/-- **STANDARD IDENTIFICATION (pointwise).**  An endomorphism is intrinsically
`B_𝒮`-skew iff its Task-9 coordinate matrix lies in the standard `𝔰𝔬(1,3)`. -/
theorem mem_gB_iff_mem_so13Mat (A : Module.End ℝ Spin) :
    A ∈ gB ↔ endToMat A ∈ so13Mat := by
  constructor
  · intro hA
    apply matrix_eq_zero_of_dotProduct
    intro v w
    obtain ⟨x, rfl⟩ : ∃ x : Spin, spinToVec x = v := ⟨spinToVec.symm v, by simp⟩
    obtain ⟨y, rfl⟩ : ∃ y : Spin, spinToVec y = w := ⟨spinToVec.symm w, by simp⟩
    rw [dotProduct_skew, endToMat_mulVec, endToMat_mulVec, ← BS_eq_J4, ← BS_eq_J4]
    exact hA x y
  · intro hM x y
    have h0 : spinToVec x ⬝ᵥ (((endToMat A)ᵀ * Mink4.J4 + Mink4.J4 * endToMat A)
        *ᵥ spinToVec y) = 0 := by
      rw [mem_so13Mat.1 hM]
      simp
    rw [dotProduct_skew, endToMat_mulVec, endToMat_mulVec, ← BS_eq_J4, ← BS_eq_J4] at h0
    exact h0

theorem map_gB_eq_so13Mat :
    Submodule.map (endToMat : Module.End ℝ Spin ≃ₗ[ℝ] _).toLinearMap gB = so13Mat := by
  ext M
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (mem_gB_iff_mem_so13Mat A).1 hA
  · intro hM
    refine ⟨endToMat.symm M, ?_, by simp⟩
    simp only [SetLike.mem_coe]
    rw [mem_gB_iff_mem_so13Mat]
    simpa using hM

/-- **J4 / E3 (STANDARD IDENTIFICATION).**  The intrinsic skew algebra `𝔤_B` is linearly
isomorphic to the standard matrix Lorentz Lie algebra `𝔰𝔬(1,3)`. -/
def gBEquivSo13 : gB ≃ₗ[ℝ] so13Mat :=
  (Submodule.equivMapOfInjective (endToMat : Module.End ℝ Spin ≃ₗ[ℝ] _).toLinearMap
      endToMat.injective gB).trans (LinearEquiv.ofEq _ _ map_gB_eq_so13Mat)

@[simp] theorem gBEquivSo13_coe (A : gB) :
    ((gBEquivSo13 A : so13Mat) : Matrix (Fin 4) (Fin 4) ℝ) = endToMat (A : Module.End ℝ Spin) :=
  rfl

/-- The identification intertwines the commutator brackets. -/
theorem gBEquivSo13_bracket (A B : gB) :
    ((gBEquivSo13 ⟨(A : Module.End ℝ Spin) * B - (B : Module.End ℝ Spin) * A,
        gB_bracket_mem A.2 B.2⟩ : so13Mat) : Matrix (Fin 4) (Fin 4) ℝ)
      = (gBEquivSo13 A : Matrix (Fin 4) (Fin 4) ℝ) * (gBEquivSo13 B : Matrix (Fin 4) (Fin 4) ℝ)
        - (gBEquivSo13 B : Matrix (Fin 4) (Fin 4) ℝ)
          * (gBEquivSo13 A : Matrix (Fin 4) (Fin 4) ℝ) := by
  show endToMat ((A : Module.End ℝ Spin) * B - (B : Module.End ℝ Spin) * A) = _
  rw [map_sub, endToMat_mul, endToMat_mul]
  rfl

/-- **J4 (full chain).**  `Λ²𝒮 ≅ 𝔤_B ≅ 𝔰𝔬(1,3)`. -/
def bivectorEquivSo13 : (⋀[ℝ]^2 Spin) ≃ₗ[ℝ] so13Mat :=
  bivectorEquivSkew.trans gBEquivSo13

theorem finrank_so13Mat : Module.finrank ℝ so13Mat = 6 := by
  rw [← LinearEquiv.finrank_eq gBEquivSo13, finrank_gB]

end Task10
