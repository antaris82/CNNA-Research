import Bridge.AveragedChannel.Channel
import Mathlib.Analysis.CStarAlgebra.Basic
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Quantitative.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Quantitative.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open Filter
open scoped BigOperators Topology
namespace CNNA.CL89

section Norm
variable {A : Type*} [NormedRing A] [NormOneClass A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℝ A]
variable {q : ℕ} (S : Fin q → A)

omit [NormedAlgebra ℝ A] in
theorem norm_child (hS : ChildRelations S) (i : Fin q) : ‖S i‖ = 1 := by
  have h := hS i i
  simp only [↓reduceIte] at h
  have he := CStarRing.norm_star_mul_self (x := S i)
  rw [h, norm_one] at he
  nlinarith [norm_nonneg (S i)]

theorem norm_transfer_le (hq : q ≠ 0) (hS : ChildRelations S) (X : A) :
    ‖transfer S X‖ ≤ ‖X‖ := by
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hn := ne_of_gt hp
  rw [transfer, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ (q : ℝ)⁻¹ * (∑ i : Fin q, ‖star (S i) * X * S i‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hp.le)
    _ ≤ (q : ℝ)⁻¹ * (∑ _ : Fin q, ‖X‖) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖star (S i) * X * S i‖ ≤ ‖star (S i) * X‖ * ‖S i‖ := norm_mul_le _ _
        _ = ‖star (S i) * X‖ := by rw [norm_child S hS, mul_one]
        _ ≤ ‖star (S i)‖ * ‖X‖ := norm_mul_le _ _
        _ = _ := by rw [norm_star, norm_child S hS, one_mul]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem norm_transfer_iter_le (hq : q ≠ 0) (hS : ChildRelations S) (n : ℕ) (X : A) :
    ‖(transfer S)^[n] X‖ ≤ ‖X‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_transfer_le S hq hS _).trans ih

omit [NormOneClass A] [CStarRing A] in
theorem transfer_star [StarModule ℝ A] (X : A) :
    transfer S (star X) = star (transfer S X) := by
  simp only [transfer, star_smul, star_trivial, star_sum, star_mul, star_star, mul_assoc]

omit [NormOneClass A] [CStarRing A] in
theorem transfer_iter_star [StarModule ℝ A] (n : ℕ) (X : A) :
    (transfer S)^[n] (star X) = star ((transfer S)^[n] X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, transfer_star]

omit [NormOneClass A] [CStarRing A] in
theorem transfer_iter_add (n : ℕ) (X Y : A) :
    (transfer S)^[n] (X + Y) = (transfer S)^[n] X + (transfer S)^[n] Y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, transfer_add]

omit [NormOneClass A] [CStarRing A] in
theorem transfer_iter_smul (n : ℕ) (t : ℝ) (X : A) :
    (transfer S)^[n] (t • X) = t • (transfer S)^[n] X := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, transfer_smul]

omit [NormOneClass A] [CStarRing A] in
theorem transfer_iter_sub (n : ℕ) (X Y : A) :
    (transfer S)^[n] (X - Y) = (transfer S)^[n] X - (transfer S)^[n] Y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Y, transfer_iter_add, transfer_iter_smul,
    neg_one_smul, ← sub_eq_add_neg]

omit [NormOneClass A] [CStarRing A] in
theorem transfer_iter_one (hq : q ≠ 0) (hS : ChildRelations S) (n : ℕ) :
    (transfer S)^[n] (1 : A) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, transfer_one S hq hS]

omit [NormOneClass A] [CStarRing A] in
theorem transfer_affine_iter (hq : q ≠ 0) (hS : ChildRelations S)
    (M : A) (r s : ℝ) (h : transfer S M = r • M + ((1-r)*s) • (1 : A))
    (n : ℕ) :
    (transfer S)^[n] M = s • (1 : A) + r ^ n • (M - s • (1 : A)) := by
  have hfix : transfer S (s • (1 : A)) = s • (1 : A) := by
    rw [transfer_smul, transfer_one S hq hS]
  have hev : transfer S (M - s • (1 : A)) = r • (M - s • (1 : A)) := by
    have hh := transfer_iter_sub S 1 M (s • (1 : A))
    simp only [Function.iterate_one] at hh
    rw [hh, h, hfix, smul_sub, smul_smul, sub_mul, one_mul, sub_smul]
    abel
  have hi : (transfer S)^[n] (M - s • (1 : A)) =
      r ^ n • (M - s • (1 : A)) := by
    induction n with
    | zero => simp only [Function.iterate_zero_apply, pow_zero, one_smul]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, transfer_smul, hev, smul_smul, pow_succ]
  rw [transfer_iter_sub, transfer_iter_smul, transfer_iter_one S hq hS] at hi
  calc
    _ = s • (1 : A) + ((transfer S)^[n] M - s • (1 : A)) := by abel
    _ = _ := by rw [hi]
end Norm
end CNNA.CL89
