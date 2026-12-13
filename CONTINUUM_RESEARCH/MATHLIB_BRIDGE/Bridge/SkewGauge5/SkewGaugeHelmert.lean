import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
-- CL-85 (claim 68d3f207fd83458ead71629730dd174f): accepted candidate SkewGaugeHelmert.lean, body verbatim; integrated as comparison module Bridge.SkewGauge5.SkewGaugeHelmert.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open Matrix
open scoped Matrix BigOperators

namespace CNNAComparison.SkewGauge5

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℝ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

def contrast : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 1, 1], ![-1, 1, 1, 1], ![0, -2, 1, 1], ![0, 0, -3, 1], ![0, 0, 0, -4]]

def sqLengths : Fin 4 → ℝ := ![2, 6, 12, 20]

def scale : Mat4 := diagonal (fun i => (Real.sqrt (sqLengths i))⁻¹)

def basis : Matrix (Fin 5) (Fin 4) ℝ := contrast * scale

def meanPart : Mat5 := Matrix.of (fun _ _ => (1 : ℝ) / 5)

def centered : Mat5 := 1 - meanPart

theorem contrast_gram : contrastᵀ * contrast = diagonal sqLengths := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [contrast, sqLengths, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]

theorem sqLengths_pos (i : Fin 4) : 0 < sqLengths i := by
  fin_cases i <;> norm_num [sqLengths]

private theorem scale_symm : scaleᵀ = scale := Matrix.diagonal_transpose _

private theorem scale_square : scale * scale = diagonal (fun i => (sqLengths i)⁻¹) := by
  rw [scale, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  rw [← pow_two, inv_pow, Real.sq_sqrt (sqLengths_pos i).le]

theorem basis_gram : basisᵀ * basis = 1 := by
  rw [basis, Matrix.transpose_mul, scale_symm, Matrix.mul_assoc scale contrastᵀ (contrast * scale),
    ← Matrix.mul_assoc contrastᵀ contrast scale, contrast_gram, ← Matrix.mul_assoc]
  rw [scale, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  have hs : Real.sqrt (sqLengths i) ≠ 0 := (Real.sqrt_pos.2 (sqLengths_pos i)).ne'
  change (Real.sqrt (sqLengths i))⁻¹ * sqLengths i * (Real.sqrt (sqLengths i))⁻¹ = 1
  calc
    _ = (Real.sqrt (sqLengths i))⁻¹ * (Real.sqrt (sqLengths i) * Real.sqrt (sqLengths i)) *
        (Real.sqrt (sqLengths i))⁻¹ := by
      exact congrArg (fun x : ℝ => (Real.sqrt (sqLengths i))⁻¹ * x * (Real.sqrt (sqLengths i))⁻¹)
        ((Real.sq_sqrt (sqLengths_pos i).le).symm.trans (pow_two _))
    (Real.sqrt (sqLengths i))⁻¹ * (Real.sqrt (sqLengths i) * Real.sqrt (sqLengths i)) *
      (Real.sqrt (sqLengths i))⁻¹ =
        ((Real.sqrt (sqLengths i))⁻¹ * Real.sqrt (sqLengths i)) *
        (Real.sqrt (sqLengths i) * (Real.sqrt (sqLengths i))⁻¹) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hs, mul_inv_cancel₀ hs, one_mul]

theorem basis_range_projection : basis * basisᵀ = centered := by
  rw [basis, Matrix.transpose_mul, scale_symm, Matrix.mul_assoc contrast scale (scale * contrastᵀ),
    ← Matrix.mul_assoc scale scale contrastᵀ,
    scale_square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centered, meanPart, contrast, sqLengths, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.diagonal_apply, Matrix.one_apply]

theorem centered_transpose : centeredᵀ = centered := by
  rw [centered, Matrix.transpose_sub, Matrix.transpose_one]
  rfl

theorem centered_square : centered * centered = centered := by
  rw [← basis_range_projection, Matrix.mul_assoc basis basisᵀ (basis * basisᵀ),
    ← Matrix.mul_assoc basisᵀ basis basisᵀ, basis_gram, Matrix.one_mul]

theorem centered_basis : centered * basis = basis := by
  rw [← basis_range_projection, Matrix.mul_assoc, basis_gram, Matrix.mul_one]

theorem basis_transpose_centered : basisᵀ * centered = basisᵀ := by
  rw [← basis_range_projection, ← Matrix.mul_assoc, basis_gram, Matrix.one_mul]

theorem counting_metric (x y : Fin 4 → ℝ) :
    (basis *ᵥ x) ⬝ᵥ (basis *ᵥ y) = x ⬝ᵥ y := by
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, basis_gram, Matrix.one_mulVec]
  exact dotProduct_comm _ _

theorem centered_fixed_iff (v : Fin 5 → ℝ) :
    centered *ᵥ v = v ↔ ∑ i, v i = 0 := by
  rw [centered, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self]
  constructor
  · intro h
    have e := congrFun h (0 : Fin 5)
    change ∑ j, ((1 : ℝ) / 5) * v j = 0 at e
    rw [← Finset.mul_sum, mul_eq_zero] at e
    exact e.resolve_left (by norm_num)
  · intro h
    funext i
    change ∑ j, ((1 : ℝ) / 5) * v j = 0
    rw [← Finset.mul_sum, h, mul_zero]

theorem basis_range : Set.range basis.mulVec = {v | ∑ i, v i = 0} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact (centered_fixed_iff _).mp (by rw [Matrix.mulVec_mulVec, centered_basis])
  · intro hv
    exact ⟨basisᵀ *ᵥ v, by rw [Matrix.mulVec_mulVec, basis_range_projection, (centered_fixed_iff _).mpr hv]⟩

theorem supported_iff_rowZero (A : Mat5) :
    A * centered = A ↔ ∀ i, ∑ j, A i j = 0 := by
  rw [centered, mul_sub, mul_one, sub_eq_self]
  constructor
  · intro h i
    have e := congrFun (congrFun h i) (0 : Fin 5)
    change ∑ j, A i j * ((1 : ℝ) / 5) = 0 at e
    rw [← Finset.sum_mul, mul_eq_zero] at e
    exact e.resolve_right (by norm_num)
  · intro h
    ext i j
    change ∑ k, A i k * ((1 : ℝ) / 5) = 0
    rw [← Finset.sum_mul, h i, zero_mul]

theorem supported_left {A : Mat5} (hsk : Aᵀ = -A) (hs : A * centered = A) :
    centered * A = A := by
  have h := congrArg Matrix.transpose hs
  rw [Matrix.transpose_mul, centered_transpose, hsk, Matrix.mul_neg] at h
  exact neg_injective h

abbrev So4 := LieAlgebra.Orthogonal.so (Fin 4) ℝ

def Gauge5 : LieSubalgebra ℝ Mat5 where
  carrier := {A | Aᵀ = -A ∧ A * centered = A}
  zero_mem' := by
    change (0 : Mat5)ᵀ = -0 ∧ 0 * centered = 0
    simp only [Matrix.transpose_zero, neg_zero, zero_mul, and_self]
  add_mem' {A B} hA hB := by
    change Aᵀ = -A ∧ A * centered = A at hA
    change Bᵀ = -B ∧ B * centered = B at hB
    change (A + B)ᵀ = -(A + B) ∧ (A + B) * centered = A + B
    exact ⟨by rw [Matrix.transpose_add, hA.1, hB.1, neg_add], by rw [add_mul, hA.2, hB.2]⟩
  smul_mem' c A hA := by
    change Aᵀ = -A ∧ A * centered = A at hA
    change (c • A)ᵀ = -(c • A) ∧ (c • A) * centered = c • A
    exact ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg], by rw [Matrix.smul_mul, hA.2]⟩
  lie_mem' {A B} hA hB := by
    change Aᵀ = -A ∧ A * centered = A at hA
    change Bᵀ = -B ∧ B * centered = B at hB
    change ⁅A, B⁆ᵀ = -⁅A, B⁆ ∧ (A * B - B * A) * centered = A * B - B * A
    constructor
    · rw [Matrix.lie_transpose, hA.1, hB.1]
      change (-B) * (-A) - (-A) * (-B) = -(A * B - B * A)
      rw [neg_mul_neg, neg_mul_neg, neg_sub]
    · rw [sub_mul, mul_assoc, mul_assoc, hA.2, hB.2]

theorem mem_Gauge5 (A : Mat5) : A ∈ Gauge5 ↔ Aᵀ = -A ∧ ∀ i, ∑ j, A i j = 0 := by
  change (Aᵀ = -A ∧ A * centered = A) ↔ _
  rw [supported_iff_rowZero]

def restrict (A : Mat5) : Mat4 := basisᵀ * A * basis

def extend (X : Mat4) : Mat5 := basis * X * basisᵀ

theorem restrict_skew {A : Mat5} (h : Aᵀ = -A) : (restrict A)ᵀ = -(restrict A) := by
  simp only [restrict, Matrix.transpose_mul, Matrix.transpose_transpose, h,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

theorem extend_mem {X : Mat4} (h : Xᵀ = -X) : extend X ∈ Gauge5 := by
  change (extend X)ᵀ = -(extend X) ∧ extend X * centered = extend X
  constructor
  · simp only [extend, Matrix.transpose_mul, Matrix.transpose_transpose, h,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · rw [extend, Matrix.mul_assoc _ basisᵀ centered, basis_transpose_centered]

theorem restrict_extend (X : Mat4) : restrict (extend X) = X := by
  rw [restrict, extend, ← Matrix.mul_assoc basisᵀ (basis * X) basisᵀ,
    ← Matrix.mul_assoc basisᵀ basis X, basis_gram, Matrix.one_mul,
    Matrix.mul_assoc X basisᵀ basis, basis_gram, Matrix.mul_one]

theorem extend_restrict {A : Mat5} (h : A ∈ Gauge5) : extend (restrict A) = A := by
  change Aᵀ = -A ∧ A * centered = A at h
  rw [extend, restrict, ← Matrix.mul_assoc basis (basisᵀ * A) basis,
    ← Matrix.mul_assoc basis basisᵀ A, basis_range_projection, supported_left h.1 h.2,
    Matrix.mul_assoc A basis basisᵀ, basis_range_projection, h.2]

private theorem restrict_mul {A B : Mat5} (hA : A * centered = A) :
    restrict (A * B) = restrict A * restrict B := by
  rw [restrict, restrict, restrict]
  symm
  rw [Matrix.mul_assoc (basisᵀ * A) basis ((basisᵀ * B) * basis),
    ← Matrix.mul_assoc basis (basisᵀ * B) basis,
    ← Matrix.mul_assoc basis basisᵀ B, basis_range_projection,
    ← Matrix.mul_assoc (basisᵀ * A) (centered * B) basis,
    Matrix.mul_assoc basisᵀ A (centered * B),
    ← mul_assoc A centered B, hA]

def gaugeEquiv : Gauge5 ≃ₗ⁅ℝ⁆ So4 where
  toFun A := ⟨restrict A, (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).mpr
    (restrict_skew (show (A : Mat5)ᵀ = -(A : Mat5) from A.property.1))⟩
  invFun X := ⟨extend X, extend_mem ((LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).mp X.property)⟩
  left_inv A := Subtype.ext (extend_restrict A.property)
  right_inv X := Subtype.ext (restrict_extend X)
  map_add' A B := Subtype.ext (by
    change restrict ((A : Mat5) + (B : Mat5)) = restrict A + restrict B
    rw [restrict, Matrix.mul_add, Matrix.add_mul]
    rfl)
  map_smul' c A := Subtype.ext (by
    change restrict (c • (A : Mat5)) = c • restrict A
    rw [restrict, Matrix.mul_smul, Matrix.smul_mul]
    rfl)
  map_lie' {A B} := Subtype.ext (by
    change restrict ((A : Mat5) * (B : Mat5) - (B : Mat5) * (A : Mat5)) =
      restrict A * restrict B - restrict B * restrict A
    calc
      _ = restrict ((A : Mat5) * (B : Mat5)) - restrict ((B : Mat5) * (A : Mat5)) := by
        unfold restrict
        rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by rw [restrict_mul A.property.2, restrict_mul B.property.2])


end

end CNNAComparison.SkewGauge5
