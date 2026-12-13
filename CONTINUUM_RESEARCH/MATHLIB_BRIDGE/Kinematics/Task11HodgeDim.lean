import Kinematics.CompatibilityImports
import Kinematics.Task11HodgeSplit

/-!
# Task 11, Phase III, obligation D3 (refinement) : the dimensions of the Hodge eigenspaces

`Kinematics/Task11HodgeSplit.lean` proved that the complexified bivector space
`Λ²_ℂ = ℂ ⊗_ℝ Λ²𝒮` is the internal direct sum of the two eigenspaces

`Λ²₊ = ker(⋆_ℂ - i)`,   `Λ²₋ = ker(⋆_ℂ + i)`

and left their dimensions open (`NOT_YET_FORMALIZED` at the end of Phase III).  This module
closes that gap:

`Task11.finrank_LamPlus : finrank ℂ Λ²₊ = 3`,
`Task11.finrank_LamMinus : finrank ℂ Λ²₋ = 3`.

The proof uses no new input.  Only two facts enter:

* `finrank ℂ Λ²_ℂ = finrank ℝ Λ²𝒮 = 6` (scalar extension, Task 10 `finrank_extPow2`), so
  the complex dimensions of the two complementary eigenspaces sum to `6`;
* `⋆_ℂ` is the scalar extension of a **real** operator, hence commutes with the
  conjugation `c ⊗ z ↦ c̄ ⊗ z`, which is a conjugate-linear involution exchanging the two
  eigenspaces.  Therefore the two dimensions are equal, and each is `3`.

Status ledger: `DERIVED` (no new primitive and no comparison object; the conjugation is
built from the scalar field alone).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000

namespace Task11

open Module TensorProduct Task9 Task10

/-! ## Membership in the eigenspaces -/

theorem mem_LamPlus_iff {x : LamC} : x ∈ LamPlus ↔ hodgeC x = Complex.I • x := by
  simp [LamPlus, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

theorem mem_LamMinus_iff {x : LamC} : x ∈ LamMinus ↔ hodgeC x = -(Complex.I • x) := by
  simp [LamMinus, LinearMap.mem_ker, LinearMap.add_apply, add_eq_zero_iff_eq_neg]

/-! ## The dimension of the complexified bivector space -/

/-- `Λ²_ℂ` has complex dimension `6`: scalar extension does not change the rank. -/
theorem finrank_LamC : finrank ℂ LamC = 6 :=
  (Module.finrank_baseChange (R := ℂ) (S := ℝ) (M' := ⋀[ℝ]^2 Spin)).trans finrank_extPow2

/-! ## The conjugation of the scalar extension -/

/-- The conjugation `c ⊗ z ↦ c̄ ⊗ z` of the complexified bivector space.  It is only
`ℝ`-linear; over `ℂ` it is conjugate-linear. -/
def conjC : LamC →ₗ[ℝ] LamC :=
  TensorProduct.map (Complex.conjAe.toLinearMap) LinearMap.id

@[simp] theorem conjC_tmul (c : ℂ) (z : ⋀[ℝ]^2 Spin) :
    conjC (c ⊗ₜ[ℝ] z) = (starRingEnd ℂ) c ⊗ₜ[ℝ] z := rfl

theorem conjC_conjC (x : LamC) : conjC (conjC x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c z => rw [conjC_tmul, conjC_tmul, Complex.conj_conj]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem conjC_smul (a : ℂ) (x : LamC) :
    conjC (a • x) = (starRingEnd ℂ) a • conjC x := by
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
      rw [TensorProduct.smul_tmul', conjC_tmul, conjC_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, map_mul]
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, smul_add]

/-- The conjugation commutes with `⋆_ℂ`, because `⋆_ℂ` is the scalar extension of a real
operator. -/
theorem conjC_hodgeC (x : LamC) : conjC (hodgeC x) = hodgeC (conjC x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c z => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Conjugation maps the self-dual part into the anti-self-dual part. -/
theorem conjC_mem_LamMinus {x : LamC} (hx : x ∈ LamPlus) : conjC x ∈ LamMinus := by
  rw [mem_LamPlus_iff] at hx
  rw [mem_LamMinus_iff, ← conjC_hodgeC, hx, conjC_smul]
  simp

/-- Conjugation maps the anti-self-dual part into the self-dual part. -/
theorem conjC_mem_LamPlus {x : LamC} (hx : x ∈ LamMinus) : conjC x ∈ LamPlus := by
  rw [mem_LamMinus_iff] at hx
  rw [mem_LamPlus_iff, ← conjC_hodgeC, hx, map_neg, conjC_smul]
  simp

/-- The conjugation restricts to an `ℝ`-linear isomorphism `Λ²₊ ≃ Λ²₋`. -/
def conjEquivPlusMinus :
    (LamPlus.restrictScalars ℝ) ≃ₗ[ℝ] (LamMinus.restrictScalars ℝ) :=
  LinearEquiv.ofLinearMap
    (LinearMap.codRestrict (LamMinus.restrictScalars ℝ)
      (conjC.comp (LamPlus.restrictScalars ℝ).subtype)
      (fun x => conjC_mem_LamMinus x.2))
    (LinearMap.codRestrict (LamPlus.restrictScalars ℝ)
      (conjC.comp (LamMinus.restrictScalars ℝ).subtype)
      (fun x => conjC_mem_LamPlus x.2))
    (by ext x; exact conjC_conjC (x : LamC))
    (by ext x; exact conjC_conjC (x : LamC))

/-! ## The dimensions -/

theorem finrank_real_eq_two_mul (W : Submodule ℂ LamC) :
    finrank ℝ (W.restrictScalars ℝ) = 2 * finrank ℂ W := by
  have h := Module.finrank_mul_finrank ℝ ℂ W
  rw [Complex.finrank_real_complex] at h
  have e : finrank ℝ (W.restrictScalars ℝ) = finrank ℝ W :=
    LinearEquiv.finrank_eq ((Submodule.restrictScalarsEquiv ℝ ℂ LamC W).restrictScalars ℝ)
  rw [e, ← h]

theorem finrank_LamPlus_eq_finrank_LamMinus :
    finrank ℂ LamPlus = finrank ℂ LamMinus := by
  have h : finrank ℝ (LamPlus.restrictScalars ℝ) = finrank ℝ (LamMinus.restrictScalars ℝ) :=
    conjEquivPlusMinus.finrank_eq
  rw [finrank_real_eq_two_mul, finrank_real_eq_two_mul] at h
  omega

theorem finrank_LamPlus_add_finrank_LamMinus :
    finrank ℂ LamPlus + finrank ℂ LamMinus = 6 := by
  rw [Submodule.finrank_add_eq_of_isCompl hodge_complex_split, finrank_LamC]

/-- **D3 (refinement).**  The self-dual part has complex dimension `3`. -/
theorem finrank_LamPlus : finrank ℂ LamPlus = 3 := by
  have h := finrank_LamPlus_add_finrank_LamMinus
  rw [← finrank_LamPlus_eq_finrank_LamMinus] at h
  omega

/-- **D3 (refinement).**  The anti-self-dual part has complex dimension `3`. -/
theorem finrank_LamMinus : finrank ℂ LamMinus = 3 := by
  rw [← finrank_LamPlus_eq_finrank_LamMinus]; exact finrank_LamPlus

/-- Both eigenspaces are nonzero; in particular the split is not trivial. -/
theorem LamPlus_ne_bot : LamPlus ≠ ⊥ := by
  intro h
  have h3 := finrank_LamPlus
  rw [h] at h3
  simp at h3

theorem LamMinus_ne_bot : LamMinus ≠ ⊥ := by
  intro h
  have h3 := finrank_LamMinus
  rw [h] at h3
  simp at h3

end Task11
