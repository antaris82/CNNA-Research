import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic
-- CL-58 (claim 60f39f09b1884627890c7d6deee1fb9c): accepted candidate MarkedFormStabilizer.lean, body verbatim; integrated as comparison module Bridge.MarkedForm.MarkedFormStabilizer.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.MarkedStabilizer

open Matrix
open scoped Matrix

noncomputable section

abbrev TimeIndex := Fin 1
abbrev SpaceIndex := Fin 3
abbrev ChartIndex := TimeIndex ⊕ SpaceIndex
abbrev ChartMatrix := Matrix ChartIndex ChartIndex ℝ

def mark : ChartMatrix := fromBlocks (1 : Matrix TimeIndex TimeIndex ℝ) 0 0
  (-1 : Matrix SpaceIndex SpaceIndex ℝ)

def Preserves (A S : ChartMatrix) : Prop := Aᵀ * S * A = S

theorem preserves_iff_pair (A S : ChartMatrix) :
    Preserves A S ↔ ∀ x y, (A *ᵥ x) ⬝ᵥ (S *ᵥ (A *ᵥ y)) = x ⬝ᵥ (S *ᵥ y) := by
  have move (x y : ChartIndex → ℝ) :
      (A *ᵥ x) ⬝ᵥ (S *ᵥ (A *ᵥ y)) = x ⬝ᵥ ((Aᵀ * S * A) *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec]
  constructor
  · intro h x y
    rw [move, h]
  · intro h
    apply Matrix.ext
    intro i j
    have e := (move (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))).symm.trans
      (h (Pi.single i 1) (Pi.single j 1))
    simpa only [single_dotProduct, one_mul, mulVec_single_one, col_apply] using e

theorem preserves_mark_iff_commutes (A : ChartMatrix) (h : Aᵀ * A = 1) :
    Preserves A mark ↔ mark * A = A * mark := by
  have h' : A * Aᵀ = 1 := mul_eq_one_comm.mp h
  constructor
  · intro eq
    unfold Preserves at eq
    calc
      mark * A = A * (Aᵀ * mark * A) := by rw [← mul_assoc A, ← mul_assoc A, h', one_mul]
      _ = A * mark := by rw [eq]
  · intro eq
    unfold Preserves
    rw [mul_assoc, eq, ← mul_assoc, h, one_mul]

theorem commutes_mark_iff_off_blocks (A : ChartMatrix) :
    mark * A = A * mark ↔ A.toBlocks₁₂ = 0 ∧ A.toBlocks₂₁ = 0 := by
  constructor
  · intro h
    have h₁ := congrArg Matrix.toBlocks₁₂ h
    have h₂ := congrArg Matrix.toBlocks₂₁ h
    have hA := fromBlocks_toBlocks A
    rw [← hA] at h₁ h₂
    simp only [mark, fromBlocks_multiply, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg] at h₁ h₂
    constructor
    · ext i j
      have hh := congrArg (fun M : Matrix TimeIndex SpaceIndex ℝ => M i j) h₁
      change A.toBlocks₁₂ i j = -A.toBlocks₁₂ i j at hh
      change A.toBlocks₁₂ i j = 0
      linarith
    · ext i j
      have hh := congrArg (fun M : Matrix SpaceIndex TimeIndex ℝ => M i j) h₂
      change -A.toBlocks₂₁ i j = A.toBlocks₂₁ i j at hh
      change A.toBlocks₂₁ i j = 0
      linarith
  · rintro ⟨hb,hc⟩
    rw [← fromBlocks_toBlocks A, hb, hc]
    simp only [mark, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero]
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one]

theorem block_orthogonal_iff (C : Matrix TimeIndex TimeIndex ℝ)
    (D : Matrix SpaceIndex SpaceIndex ℝ) :
    (fromBlocks C 0 0 D)ᵀ * (fromBlocks C 0 0 D) = (1 : ChartMatrix) ↔
      Cᵀ * C = 1 ∧ Dᵀ * D = 1 := by
  rw [fromBlocks_transpose]
  simp only [transpose_zero, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, rfl, rfl, h.2⟩⟩

theorem both_forms_iff_block (A : ChartMatrix) :
    (Aᵀ * A = 1 ∧ Preserves A mark) ↔
      ∃ (C : Matrix TimeIndex TimeIndex ℝ) (D : Matrix SpaceIndex SpaceIndex ℝ),
        Cᵀ * C = 1 ∧ Dᵀ * D = 1 ∧ A = fromBlocks C 0 0 D := by
  constructor
  · rintro ⟨h,hs⟩
    have ⟨hb,hc⟩ := (commutes_mark_iff_off_blocks A).mp ((preserves_mark_iff_commutes A h).mp hs)
    have hA : A = fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks A, hb, hc]
    have ⟨h₁,h₂⟩ := (block_orthogonal_iff A.toBlocks₁₁ A.toBlocks₂₂).mp (by rwa [← hA])
    exact ⟨_,_,h₁,h₂,hA⟩
  · rintro ⟨C,D,hC,hD,rfl⟩
    have h := (block_orthogonal_iff C D).mpr ⟨hC,hD⟩
    exact ⟨h, (preserves_mark_iff_commutes _ h).mpr
      ((commutes_mark_iff_off_blocks _).mpr ⟨rfl,rfl⟩)⟩

theorem mixed_entry_obstruction (A : ChartMatrix) (h : Aᵀ * A = 1)
    (hs : A.toBlocks₁₂ ≠ 0 ∨ A.toBlocks₂₁ ≠ 0) : ¬ Preserves A mark := by
  intro hp
  have hzero := (commutes_mark_iff_off_blocks A).mp ((preserves_mark_iff_commutes A h).mp hp)
  exact hs.elim (fun h => h hzero.1) (fun h => h hzero.2)



def crossMarkSwap : ChartMatrix := Matrix.swap ℝ (Sum.inl 0) (Sum.inr 0)

theorem crossMarkSwap_positive : crossMarkSwapᵀ * crossMarkSwap = 1 := by
  unfold crossMarkSwap
  rw [Matrix.transpose_swap, Matrix.swap_mul_self]

theorem crossMarkSwap_not_signed : ¬ Preserves crossMarkSwap mark := by
  apply mixed_entry_obstruction crossMarkSwap crossMarkSwap_positive
  left
  intro h
  have hh := congrArg (fun M : Matrix TimeIndex SpaceIndex ℝ => M 0 0) h
  change crossMarkSwap (Sum.inl 0) (Sum.inr 0) = 0 at hh
  have h₁ : crossMarkSwap (Sum.inl 0) (Sum.inr 0) = 1 := by
    have q := Matrix.swap_mul_apply_left (Sum.inl (0 : TimeIndex)) (Sum.inr (0 : SpaceIndex))
      (Sum.inr (0 : SpaceIndex)) (1 : ChartMatrix)
    rw [Matrix.mul_one,Matrix.one_apply_eq] at q
    exact q
  exact one_ne_zero (h₁.symm.trans hh)


def signedAxialBoost : ChartMatrix := Matrix.of fun i j =>
  if (i = Sum.inl 0 ∨ i = Sum.inr 0) ∧ (j = Sum.inl 0 ∨ j = Sum.inr 0) then
    if i = j then 5/4 else 3/4
  else if i = j then 1 else 0

theorem signedAxialBoost_signed : Preserves signedAxialBoost mark := by
  unfold Preserves
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
      signedAxialBoost, mark, fromBlocks, Matrix.one_apply]

theorem signedAxialBoost_not_positive : signedAxialBoostᵀ * signedAxialBoost ≠ 1 := by
  intro h
  have hh := congrArg (fun M : ChartMatrix => M (Sum.inl 0) (Sum.inl 0)) h
  norm_num [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
    signedAxialBoost, Matrix.one_apply] at hh

theorem orthogonal_mark : mark ∈ Matrix.orthogonalGroup ChartIndex ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
  apply (block_orthogonal_iff _ _).mpr
  simp only [transpose_one, transpose_neg, one_mul, neg_mul_neg, and_self]

def markingElement : Matrix.orthogonalGroup ChartIndex ℝ := ⟨mark, orthogonal_mark⟩

def simultaneousSubgroup : Subgroup (Matrix.orthogonalGroup ChartIndex ℝ) :=
  Subgroup.centralizer ({markingElement} : Set (Matrix.orthogonalGroup ChartIndex ℝ))

theorem mem_simultaneous_iff (A : Matrix.orthogonalGroup ChartIndex ℝ) :
    A ∈ simultaneousSubgroup ↔ Preserves A.val mark := by
  rw [preserves_mark_iff_commutes A.val ((Matrix.mem_orthogonalGroup_iff' _ _).mp A.prop)]
  constructor
  · intro h
    exact congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp h) _ (Set.mem_singleton _))
  · intro h
    apply Subgroup.mem_centralizer_iff.mpr
    intro M hM
    have hm : M = markingElement := Set.mem_singleton_iff.mp hM
    subst M
    exact Subtype.ext h

def orthogonalBlocks (C : Matrix.orthogonalGroup TimeIndex ℝ)
    (D : Matrix.orthogonalGroup SpaceIndex ℝ) : simultaneousSubgroup := by
  have h := (block_orthogonal_iff C.val D.val).mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mp C.prop, (Matrix.mem_orthogonalGroup_iff' _ _).mp D.prop⟩
  let A : Matrix.orthogonalGroup ChartIndex ℝ := ⟨_, (Matrix.mem_orthogonalGroup_iff' _ _).mpr h⟩
  refine ⟨A, (mem_simultaneous_iff A).mpr ((preserves_mark_iff_commutes _ h).mpr ?_)⟩
  exact (commutes_mark_iff_off_blocks _).mpr ⟨rfl,rfl⟩

theorem simultaneous_block_recovery (A : simultaneousSubgroup) :
    A.val.val = fromBlocks A.val.val.toBlocks₁₁ 0 0 A.val.val.toBlocks₂₂ := by
  have hpos := (Matrix.mem_orthogonalGroup_iff' _ _).mp A.val.prop
  have hpres := (mem_simultaneous_iff A.val).mp A.prop
  obtain ⟨h₁,h₂⟩ := (commutes_mark_iff_off_blocks _).mp ((preserves_mark_iff_commutes _ hpos).mp hpres)
  calc
    A.val.val = fromBlocks A.val.val.toBlocks₁₁ A.val.val.toBlocks₁₂
        A.val.val.toBlocks₂₁ A.val.val.toBlocks₂₂ := (fromBlocks_toBlocks _).symm
    _ = _ := by rw [h₁,h₂]

def separateBlocks (A : simultaneousSubgroup) :
    Matrix.orthogonalGroup TimeIndex ℝ × Matrix.orthogonalGroup SpaceIndex ℝ := by
  have h : (fromBlocks A.val.val.toBlocks₁₁ 0 0 A.val.val.toBlocks₂₂)ᵀ *
      (fromBlocks A.val.val.toBlocks₁₁ 0 0 A.val.val.toBlocks₂₂) = 1 := by
    rw [← simultaneous_block_recovery A]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp A.val.prop
  obtain ⟨ht,hs⟩ := (block_orthogonal_iff _ _).mp h
  exact (⟨_, (Matrix.mem_orthogonalGroup_iff' _ _).mpr ht⟩,
    ⟨_, (Matrix.mem_orthogonalGroup_iff' _ _).mpr hs⟩)

def blockGroupEquiv :
    Matrix.orthogonalGroup TimeIndex ℝ × Matrix.orthogonalGroup SpaceIndex ℝ
      ≃* simultaneousSubgroup where
  toFun x := orthogonalBlocks x.1 x.2
  invFun := separateBlocks
  left_inv x := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv A := Subtype.ext (Subtype.ext (simultaneous_block_recovery A).symm)
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    change fromBlocks (x.1.val * y.1.val) 0 0 (x.2.val * y.2.val) =
      fromBlocks x.1.val 0 0 x.2.val * fromBlocks y.1.val 0 0 y.2.val
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]

theorem time_coordinate_cases (A : simultaneousSubgroup) :
    A.val.val (Sum.inl 0) (Sum.inl 0) = 1 ∨ A.val.val (Sum.inl 0) (Sum.inl 0) = -1 := by
  let C := (separateBlocks A).1
  have h := (Matrix.mem_orthogonalGroup_iff' _ _).mp C.prop
  have hh := congrArg (fun M : Matrix TimeIndex TimeIndex ℝ => M 0 0) h
  simp only [Matrix.mul_apply, Fin.sum_univ_one, transpose_apply, Matrix.one_apply_eq] at hh
  change A.val.val (Sum.inl 0) (Sum.inl 0) * A.val.val (Sum.inl 0) (Sum.inl 0) = 1 at hh
  have zz : (A.val.val (Sum.inl 0) (Sum.inl 0) - 1) *
      (A.val.val (Sum.inl 0) (Sum.inl 0) + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp zz with h₁ | h₂
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem future_proper_iff (A : simultaneousSubgroup) :
    (0 < A.val.val (Sum.inl 0) (Sum.inl 0) ∧ A.val.val.det = 1) ↔
      ∃ D : Matrix.specialOrthogonalGroup SpaceIndex ℝ,
        A.val.val = fromBlocks (1 : Matrix TimeIndex TimeIndex ℝ) 0 0 D.val := by
  constructor
  · rintro ⟨hp,hd⟩
    have htime := (time_coordinate_cases A).resolve_right (fun h => by rw [h] at hp; linarith)
    have hC : A.val.val.toBlocks₁₁ = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hi,hj, Matrix.one_apply_eq]
      exact htime
    have hA := simultaneous_block_recovery A
    rw [hC] at hA
    have hdet := congrArg Matrix.det hA
    rw [Matrix.det_fromBlocks_zero₂₁, det_one, one_mul, hd] at hdet
    let D := (separateBlocks A).2
    exact ⟨⟨D.val, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨D.prop,hdet.symm⟩⟩,hA⟩
  · rintro ⟨D,hA⟩
    rw [hA, Matrix.det_fromBlocks_zero₂₁, det_one, one_mul]
    constructor
    · change 0 < (1 : Matrix TimeIndex TimeIndex ℝ) 0 0
      rw [Matrix.one_apply_eq]
      exact one_pos
    · exact (Matrix.mem_specialOrthogonalGroup_iff.mp D.prop).2

end
end CNNAComparison.MarkedStabilizer
