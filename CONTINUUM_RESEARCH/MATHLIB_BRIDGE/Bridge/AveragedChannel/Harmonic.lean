import Bridge.AveragedChannel.Channel
import Mathlib.Tactic.NoncommRing
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Harmonic.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Harmonic.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped BigOperators
namespace CNNA.CL89

section Algebra
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
variable {q : ℕ} (S : Fin q → A)

noncomputable def barycenter : A := (q : ℝ)⁻¹ • ∑ i, S i

noncomputable def defect : A := 1 - (q : ℝ) • (barycenter S * star (barycenter S))

omit [StarModule ℝ A] in
theorem star_child_barycenter (hS : ChildRelations S) (i : Fin q) :
    star (S i) * barycenter S = (q : ℝ)⁻¹ • 1 := by
  unfold barycenter ChildRelations at *
  rw [mul_smul_comm, Finset.mul_sum]
  simp only [hS, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem star_barycenter_child (hS : ChildRelations S) (i : Fin q) :
    star (barycenter S) * S i = (q : ℝ)⁻¹ • 1 := by
  have h := congrArg star (star_child_barycenter S hS i)
  simpa only [star_mul, star_star, star_smul, star_trivial, star_one] using h

theorem star_barycenter_barycenter (hS : ChildRelations S) :
    star (barycenter S) * barycenter S = (q : ℝ)⁻¹ • 1 := by
  conv_lhs => arg 2; unfold barycenter
  rw [mul_smul_comm, Finset.mul_sum]
  simp only [star_barycenter_child S hS, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  by_cases hq : q = 0
  · subst q
    simp only [Nat.cast_zero, inv_zero, zero_mul, zero_smul]
  · have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    rw [mul_inv_cancel₀ hn, mul_one]

theorem defect_star : star (defect S) = defect S := by
  simp only [defect, star_sub, star_one, star_smul, star_trivial, star_mul, star_star]

theorem defect_child (hq : q ≠ 0) (hS : ChildRelations S) (i : Fin q) :
    defect S * S i = S i - barycenter S := by
  have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [defect, sub_mul, one_mul, smul_mul_assoc, mul_assoc, star_barycenter_child S hS,
    mul_smul_comm, mul_one, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem defect_idem (hq : q ≠ 0) (hS : ChildRelations S) :
    defect S * defect S = defect S := by
  have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hz : defect S * barycenter S = 0 := by
    conv_lhs => arg 2; unfold barycenter
    rw [mul_smul_comm, Finset.mul_sum]
    simp only [defect_child S hq hS, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [barycenter, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self, smul_zero]
  conv_lhs => arg 2; unfold defect
  rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc, hz, zero_mul, smul_zero, sub_zero]

theorem sum_defect_child (hq : q ≠ 0) (hS : ChildRelations S) :
    (∑ i, defect S * S i) = 0 := by
  have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  simp only [defect_child S hq hS, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, barycenter, smul_smul]
  rw [mul_inv_cancel₀ hn, one_smul, sub_self]

theorem sum_child_star_defect (hq : q ≠ 0) (hS : ChildRelations S) :
    (∑ i, star (S i) * defect S) = 0 := by
  have h := congrArg star (sum_defect_child S hq hS)
  simpa only [star_sum, star_mul, defect_star, star_zero] using h

theorem transfer_defect (hq : q ≠ 0) (hS : ChildRelations S) :
    transfer S (defect S) = (1 - (q : ℝ)⁻¹) • 1 := by
  have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have h (i : Fin q) : star (S i) * defect S * S i = (1 - (q : ℝ)⁻¹) • 1 := by
    rw [mul_assoc, defect_child S hq hS, mul_sub, star_child_barycenter S hS,
      sub_smul, one_smul]
    exact congrArg (fun x : A => x - (q : ℝ)⁻¹ • 1) (by
      have hh := hS i i
      simpa only [↓reduceIte] using hh)
  simp only [transfer, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem transfer_lift_gram (hq : q ≠ 0) (hS : ChildRelations S)
    (J : A) (hJ : J = defect S + barycenter S * J) :
    transfer S (J * star J) =
      (q : ℝ)⁻¹ ^ 2 • (J * star J) + (1 - (q : ℝ)⁻¹) • 1 := by
  have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  let r : ℝ := (q : ℝ)⁻¹
  have hi (i : Fin q) : star (S i) * J = star (S i) * defect S + r • J := by
    conv_lhs => arg 2; rw [hJ]
    rw [mul_add, ← mul_assoc, star_child_barycenter S hS, smul_mul_assoc, one_mul]
  have hj (i : Fin q) : star J * S i = defect S * S i + r • star J := by
    have h := congrArg star (hi i)
    simpa only [star_mul, star_star, star_add, defect_star, star_smul, star_trivial] using h
  have h (i : Fin q) : star (S i) * (J * star J) * S i =
      (star (S i) * defect S * S i
        + r • (star (S i) * defect S * star J))
        + r • (J * (defect S * S i)) + r ^ 2 • (J * star J) := by
    have ha : star (S i) * (J * star J) * S i = (star (S i) * J) * (star J * S i) := by
      simp only [mul_assoc]
    rw [ha, hi, hj, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two]
    have hb : (star (S i) * defect S) * (defect S * S i) =
        star (S i) * defect S * S i := by
      calc
        _ = star (S i) * (defect S * defect S) * S i := by simp only [mul_assoc]
        _ = _ := by rw [defect_idem S hq hS]
    rw [hb, add_assoc (_ + _) _ _]
  have hx : (∑ i, star (S i) * defect S * star J) = 0 := by
    rw [← Finset.sum_mul, sum_child_star_defect S hq hS, zero_mul]
  have hy : (∑ i, J * (defect S * S i)) = 0 := by
    rw [← Finset.mul_sum, sum_defect_child S hq hS, mul_zero]
  change r • (∑ i, _) = _
  simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum, hx, hy, smul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  rw [smul_add, smul_smul, ← mul_assoc]
  have hr : r * (q : ℝ) = 1 := inv_mul_cancel₀ hn
  rw [show r * r ^ 2 * (q : ℝ) = r ^ 2 by rw [mul_comm r (r ^ 2), mul_assoc, hr, mul_one], add_comm]
  exact congrArg (fun x => r ^ 2 • (J * star J) + x) (transfer_defect S hq hS)

theorem transfer_harmonic (hq : q ≠ 0) (hS : ChildRelations S)
    (J : A) (hJ : J = defect S + barycenter S * J) :
    let M := (1 - (q : ℝ)⁻¹) • (J * star J)
    transfer S M = (q : ℝ)⁻¹ ^ 2 • M + (1 - (q : ℝ)⁻¹) ^ 2 • 1 := by
  dsimp only
  rw [transfer_smul, transfer_lift_gram S hq hS J hJ, smul_add, smul_comm (1 - (q : ℝ)⁻¹),
    smul_smul]
  rw [smul_smul, ← pow_two]
end Algebra
end CNNA.CL89
