import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring

open Module BigOperators

namespace CNNAComparison.C104Orientation

def sumRow (q : ℕ) : (Fin q → ℝ) →ₗ[ℝ] ℝ where
    toFun x := ∑ j, x j
    map_add' _x _y := Finset.sum_add_distrib
    map_smul' _t _x := (Finset.mul_sum _ _ _).symm

theorem balanced_row_dim {q : ℕ} (hq : 0 < q) :
        finrank ℝ (LinearMap.ker (sumRow q)) = q - 1 := by
    classical
    have hs : Function.Surjective (sumRow q) := by
        intro x
        let j : Fin q := ⟨0,hq⟩
        refine ⟨fun i => if i = j then x else 0, ?_⟩
        simp [sumRow]
    have hr : LinearMap.range (sumRow q) = ⊤ := LinearMap.range_eq_top.mpr hs
    have h := (sumRow q).finrank_range_add_finrank_ker
    rw [hr, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
    omega

def shallowDimension (q : ℕ) : ℕ → ℕ
    | 0 => 0
    | d + 1 => shallowDimension q d + q ^ d * (q - 1)

theorem shallow_dimension_eq {q : ℕ} (hq : 0 < q) (d : ℕ) :
        shallowDimension q d = q ^ d - 1 := by
    induction d with
    | zero => rfl
    | succ d ih =>
        rw [shallowDimension, ih, Nat.mul_sub_left_distrib, Nat.mul_one, pow_succ]
        have hp : 0 < q ^ d := Nat.pow_pos hq
        have hle : q ^ d ≤ q ^ d * q := by
            simpa only [Nat.mul_one] using Nat.mul_le_mul_left (q ^ d) hq
        omega

end CNNAComparison.C104Orientation

#print axioms CNNAComparison.C104Orientation.balanced_row_dim
#print axioms CNNAComparison.C104Orientation.shallow_dimension_eq
