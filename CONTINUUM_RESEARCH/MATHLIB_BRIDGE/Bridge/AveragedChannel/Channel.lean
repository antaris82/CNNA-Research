import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Channel.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Channel.
-- No import line was renamed; all other lines are unchanged.

open scoped BigOperators
namespace CNNA.CL89

section Algebra
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
variable {q : ℕ}

noncomputable def transfer (S : Fin q → A) (X : A) : A :=
  ((q : ℝ)⁻¹) • ∑ i, star (S i) * X * S i

def extend (S : Fin q → A) (X : A) : A :=
  ∑ i, S i * X * star (S i)

def ChildRelations (S : Fin q → A) : Prop :=
  ∀ i j, star (S i) * S j = if i = j then 1 else 0

def CompleteChild (S : Fin q → A) : Prop :=
  (∑ i, S i * star (S i)) = 1

variable (S : Fin q → A)

omit [StarRing A] [Algebra ℝ A] in
private theorem sandwich (a b X c d : A) :
    a * (b * X * c) * d = (a*b)*X*(c*d) := by
  simp only [mul_assoc]

theorem transfer_add (X Y : A) :
    transfer S (X + Y) = transfer S X + transfer S Y := by
  simp only [transfer, mul_add, add_mul, Finset.sum_add_distrib, smul_add]

theorem transfer_smul (t : ℝ) (X : A) :
    transfer S (t • X) = t • transfer S X := by
  simp only [transfer, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem transfer_zero : transfer S 0 = 0 := by
  simp only [transfer, mul_zero, zero_mul, Finset.sum_const_zero, smul_zero]

theorem transfer_one (hq : q ≠ 0) (hS : ChildRelations S) : transfer S 1 = 1 := by
  unfold ChildRelations at hS
  have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  simp only [transfer, mul_one, hS, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem transfer_extend (hq : q ≠ 0) (hS : ChildRelations S) (X : A) :
    transfer S (extend S X) = X := by
  unfold ChildRelations at hS
  have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  unfold transfer extend
  simp only [Finset.mul_sum, Finset.sum_mul]
  have h (i : Fin q) : (∑ j, star (S i) * (S j * X * star (S j)) * S i) = X := by
    calc
      _ = ∑ j, if j = i then X else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [sandwich, hS i j, hS j i]
        by_cases hij : j = i
        · subst j
          simp only [↓reduceIte, one_mul, mul_one]
        · simp only [ite_eq_right (Ne.symm hij), ite_eq_right hij, zero_mul]
      _ = X := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]

omit [Algebra ℝ A] in
theorem extend_mul (hS : ChildRelations S) (X Y : A) :
    extend S (X * Y) = extend S X * extend S Y := by
  unfold ChildRelations at hS
  unfold extend
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  symm
  calc
    _ = ∑ j, if j = i then S i * (X * Y) * star (S i) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : S i * X * star (S i) * (S j * Y * star (S j)) =
          S i * (X * ((star (S i) * S j) * Y)) * star (S j) := by
        simp only [mul_assoc]
      rw [h, hS i j]
      by_cases hij : j = i
      · subst j
        simp only [↓reduceIte, one_mul]
      · simp only [ite_eq_right (Ne.symm hij), ite_eq_right hij, zero_mul, mul_zero]
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Algebra ℝ A] in
theorem extend_star (X : A) :
    star (extend S X) = extend S (star X) := by
  simp only [extend, star_sum, star_mul, star_star, mul_assoc]

theorem transfer_iter_extend_iter (hq : q ≠ 0) (hS : ChildRelations S) (n : ℕ) (X : A) :
    (transfer S)^[n] ((extend S)^[n] X) = X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      transfer_extend S hq hS, ih]

theorem transfer_pair_push (hS : ChildRelations S) (i j : Fin q) (X : A) :
    transfer S (S i * X * star (S j)) =
      if i = j then ((q : ℝ)⁻¹) • X else 0 := by
  unfold ChildRelations at hS
  unfold transfer
  have h (k : Fin q) : star (S k) * (S i * X * star (S j)) * S k =
      if k = i ∧ i = j then X else 0 := by
    rw [sandwich, hS k i, hS j k]
    by_cases hki : k = i
    · subst k
      by_cases hij : i = j
      · subst j
        simp only [↓reduceIte, one_mul, mul_one, and_self]
      · simp only [↓reduceIte, ite_eq_right (Ne.symm hij), hij, one_mul, mul_zero, and_false]
    · simp only [zero_mul, hki, false_and, ite_false]
  simp only [h]
  split_ifs with hij
  · simp only [hij, and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [hij, and_false, ite_false, Finset.sum_const_zero, smul_zero]

theorem transfer_one_push (hS : ChildRelations S) (i : Fin q) (X : A) :
    transfer S (S i * X) = ((q : ℝ)⁻¹) • (X * S i) := by
  unfold ChildRelations at hS
  unfold transfer
  simp only [← mul_assoc, hS]
  have h (k : Fin q) : (if k = i then (1 : A) else 0) * X * S k =
      if k = i then X * S i else 0 := by
    split_ifs with hh
    · rw [hh, one_mul]
    · rw [zero_mul, zero_mul]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Algebra
end CNNA.CL89
