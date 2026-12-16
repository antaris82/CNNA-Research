import Bridge.AveragedChannel.Harmonic
import Bridge.AveragedChannel.Quantitative
import Mathlib.Analysis.Normed.Ring.Units
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Projection.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Projection.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped BigOperators
namespace CNNA.CL89

section Projection
variable {A : Type*} [NormedRing A] [NormOneClass A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℝ A] [StarModule ℝ A] [CompleteSpace A]
variable {q : ℕ} (S : Fin q → A)

noncomputable def lift : A := Ring.inverse (1 - barycenter S) * defect S

noncomputable def harmonic : A := (1 - (q : ℝ)⁻¹) • (lift S * star (lift S))

omit [CompleteSpace A] in
theorem barycenter_norm_lt_one (hq : 2 ≤ q) (hS : ChildRelations S) :
    ‖barycenter S‖ < 1 := by
  have hh : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have he := CStarRing.norm_star_mul_self (x := barycenter S)
  rw [star_barycenter_barycenter S hS, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹)] at he
  have hl := inv_lt_one_of_one_lt₀ hh
  nlinarith [norm_nonneg (barycenter S)]

theorem lift_eq (hq : 2 ≤ q) (hS : ChildRelations S) :
    lift S = defect S + barycenter S * lift S := by
  have hu := isUnit_one_sub_of_norm_lt_one (barycenter_norm_lt_one S hq hS)
  have he : (1 - barycenter S) * lift S = defect S := by
    unfold lift
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at he
  exact he

omit [CompleteSpace A] [NormOneClass A] [CStarRing A] in
theorem defect_barycenter (hq : q ≠ 0) (hS : ChildRelations S) :
    defect S * barycenter S = 0 := by
  conv_lhs => arg 2; unfold barycenter
  rw [mul_smul_comm, Finset.mul_sum, sum_defect_child S hq hS, smul_zero]

theorem star_barycenter_lift (hq : 2 ≤ q) (hS : ChildRelations S) :
    star (barycenter S) * lift S = (q : ℝ)⁻¹ • lift S := by
  have hq₀ : q ≠ 0 := by omega
  have hz : star (barycenter S) * defect S = 0 := by
    have h := congrArg star (defect_barycenter S hq₀ hS)
    simpa only [star_mul, defect_star, star_zero] using h
  conv_lhs => arg 2; rw [lift_eq S hq hS]
  rw [mul_add, hz, zero_add, ← mul_assoc, star_barycenter_barycenter S hS, smul_mul_assoc, one_mul]

theorem defect_lift (hq : 2 ≤ q) (hS : ChildRelations S) : defect S * lift S = defect S := by
  have hq₀ : q ≠ 0 := by omega
  conv_lhs => arg 2; rw [lift_eq S hq hS]
  rw [mul_add, defect_idem S hq₀ hS, ← mul_assoc, defect_barycenter S hq₀ hS, zero_mul, add_zero]

omit [NormOneClass A] [CStarRing A] [CompleteSpace A] in
theorem lift_defect (hq : 2 ≤ q) (hS : ChildRelations S) : lift S * defect S = lift S := by
  have hq₀ : q ≠ 0 := by omega
  unfold lift
  rw [mul_assoc, defect_idem S hq₀ hS]

theorem lift_gram (hq : 2 ≤ q) (hS : ChildRelations S) :
    (1 - (q : ℝ)⁻¹) • (star (lift S) * lift S) = defect S := by
  have hleft : star (lift S) * defect S = defect S := by
    have h := congrArg star (defect_lift S hq hS)
    simpa only [star_mul, defect_star] using h
  have hright : star (lift S) * barycenter S = (q : ℝ)⁻¹ • star (lift S) := by
    have h := congrArg star (star_barycenter_lift S hq hS)
    simpa only [star_mul, star_star, star_smul, star_trivial] using h
  have he : star (lift S) * lift S = defect S + (q : ℝ)⁻¹ • (star (lift S) * lift S) := by
    conv_lhs => arg 2; rw [lift_eq S hq hS]
    rw [mul_add, hleft, ← mul_assoc, hright, smul_mul_assoc]
  rw [sub_smul, one_smul, sub_eq_iff_eq_add]
  exact he

theorem harmonic_lift (hq : 2 ≤ q) (hS : ChildRelations S) :
    harmonic S * lift S = lift S := by
  unfold harmonic
  rw [smul_mul_assoc, mul_assoc, ← mul_smul_comm, lift_gram S hq hS, lift_defect S hq hS]

omit [NormOneClass A] [CStarRing A] [CompleteSpace A] in
theorem harmonic_star : star (harmonic S) = harmonic S := by
  simp only [harmonic, star_smul, star_trivial, star_mul, star_star]

theorem harmonic_idem (hq : 2 ≤ q) (hS : ChildRelations S) :
    harmonic S * harmonic S = harmonic S := by
  conv_lhs => arg 2; unfold harmonic
  rw [mul_smul_comm, ← mul_assoc, harmonic_lift S hq hS]
  rfl

theorem star_barycenter_harmonic (hq : 2 ≤ q) (hS : ChildRelations S) :
    star (barycenter S) * harmonic S = (q : ℝ)⁻¹ • harmonic S := by
  unfold harmonic
  rw [mul_smul_comm, ← mul_assoc, star_barycenter_lift S hq hS, smul_mul_assoc, smul_comm]

theorem harmonic_transfer (hq : 2 ≤ q) (hS : ChildRelations S) :
    transfer S (harmonic S) = (q : ℝ)⁻¹ ^ 2 • harmonic S + (1 - (q : ℝ)⁻¹) ^ 2 • 1 := by
  have hq₀ : q ≠ 0 := by omega
  exact transfer_harmonic S hq₀ hS _ (lift_eq S hq hS)

theorem harmonic_relaxation (hq : 2 ≤ q) (hS : ChildRelations S) (n : ℕ) :
    (transfer S)^[n] (harmonic S) =
      (((q : ℝ) - 1) / ((q : ℝ) + 1)) • (1 : A)
        + ((q : ℝ)⁻¹ ^ 2) ^ n •
          (harmonic S - (((q : ℝ) - 1) / ((q : ℝ) + 1)) • (1 : A)) := by
  have hq₀ : q ≠ 0 := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀
  have hpos : (0 : ℝ) ≤ q := by positivity
  have hq₁ : (q : ℝ) + 1 ≠ 0 := by linarith
  apply transfer_affine_iter S hq₀ hS
  have h := harmonic_transfer S hq hS
  have hh : (1 - (q : ℝ)⁻¹)^2 =
      (1 - (q : ℝ)⁻¹^2) * (((q : ℝ) - 1) / ((q : ℝ) + 1)) := by
    field_simp [hqR, hq₁]
    ring
  rw [hh] at h
  exact h
end Projection
end CNNA.CL89
