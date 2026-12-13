import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
-- CL-84 (claim 43878daddc4740f5ae69b397535fc9a8): accepted candidate InverseHaarLevelSeries.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.InverseHaarLevelSeries.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.InverseHaar

noncomputable def eig (q : ℝ) (n : ℕ) : ℝ := (q - 1) * q ^ n

theorem eig_pos {q : ℝ} (hq : 1 < q) (n : ℕ) : 0 < eig q n :=
  mul_pos (sub_pos.mpr hq) (pow_pos (lt_trans zero_lt_one hq) n)

theorem weighted_trace_level {q : ℝ} (hq : 1 < q) (n : ℕ) :
    eig q n * (eig q n)⁻¹ = 1 :=
  mul_inv_cancel₀ (ne_of_gt (eig_pos hq n))

theorem weighted_square_level {q : ℝ} (hq : 1 < q) (n : ℕ) :
    eig q n * ((eig q n)⁻¹) ^ 2 = (q - 1)⁻¹ * (q⁻¹) ^ n := by
  calc
    eig q n * ((eig q n)⁻¹) ^ 2 = (eig q n)⁻¹ := by
      rw [pow_two, ← mul_assoc, weighted_trace_level hq, one_mul]
    _ = _ := by rw [eig, mul_inv, inv_pow]

theorem weighted_square_hasSum {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ => eig q n * ((eig q n)⁻¹) ^ 2) (q / (q - 1) ^ 2) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hqd : q - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have he : (q - 1)⁻¹ * (1 - q⁻¹)⁻¹ = q / (q - 1) ^ 2 := by
    have hden : 1 - q⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq))
    field_simp [ne_of_gt hq0, hqd, hden]
  rw [← he]
  exact ((hasSum_geometric_of_lt_one (inv_nonneg.mpr hq0.le)
    (inv_lt_one_of_one_lt₀ hq)).mul_left (q - 1)⁻¹).congr_fun
      (fun n => weighted_square_level hq n)

theorem weighted_trace_not_summable {q : ℝ} (hq : 1 < q) :
    ¬ Summable (fun n : ℕ => eig q n * (eig q n)⁻¹) := by
  have he : (fun n : ℕ => eig q n * (eig q n)⁻¹) = fun _ : ℕ => (1 : ℝ) :=
    funext (weighted_trace_level hq)
  rw [he]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

end CNNAComparison.InverseHaar
