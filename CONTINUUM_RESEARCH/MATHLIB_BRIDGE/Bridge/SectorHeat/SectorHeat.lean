import Bridge.SectorHeat.SectorAverages
import Bridge.SectorHeat.BoundaryHeat
import Mathlib.MeasureTheory.Function.LpOrder
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorHeat.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorHeat.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open MeasureTheory CNNAComparison Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CL36Sector

noncomputable section

variable (q : ℕ) [NeZero q] (hq : 2 ≤ q)

omit [NeZero q] in
include hq in
private theorem qReal_gt_one : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)

def heatSummand (t : ℝ≥0) (n : ℕ) : SectorL2 q →L[ℝ] SectorL2 q :=
    boundaryHeatWeight (q : ℝ) t n • cylinderAverage q n

include hq in
theorem heatSummand_norm (t : ℝ≥0) (n : ℕ) :
    ‖heatSummand q t n‖ ≤ boundaryHeatWeight (q : ℝ) t n := by
    have hg := boundary_heat_weight_nonneg (qReal_gt_one q hq).le t.2 n
    rw [heatSummand,norm_smul,Real.norm_eq_abs]
    exact (congrArg (fun r : ℝ => r * ‖cylinderAverage q n‖) (abs_of_nonneg hg)).le.trans
        (mul_le_of_le_one_right hg (cylinderAverage_contract q n))

include hq in
theorem heatSummand_summable (t : ℝ≥0) (ht : t ≠ 0) : Summable (heatSummand q t) :=
    (boundary_heat_weights_sum (qReal_gt_one q hq) (by exact_mod_cast pos_of_ne_zero ht)).summable.of_norm_bounded
        (heatSummand_norm q hq t)

def sectorHeat (t : ℝ≥0) : SectorL2 q →L[ℝ] SectorL2 q :=
    if t = 0 then ContinuousLinearMap.id ℝ _ else ∑' n, heatSummand q t n

theorem sectorHeat_zero : sectorHeat q 0 = ContinuousLinearMap.id ℝ _ := by
    rw [sectorHeat,ite_eq_left rfl]

include hq in
theorem sectorHeat_apply_tsum (t : ℝ≥0) (ht : t ≠ 0) (f : SectorL2 q) :
    sectorHeat q t f = ∑' n, boundaryHeatWeight (q : ℝ) t n • cylinderAverage q n f := by
    rw [sectorHeat,ite_eq_right ht]
    exact (ContinuousLinearMap.apply ℝ (SectorL2 q) f).map_tsum (heatSummand_summable q hq t ht)

include hq in
theorem sectorHeat_contract (t : ℝ≥0) : ‖sectorHeat q t‖ ≤ 1 := by
    by_cases hz : t = 0
    · subst t
      rw [sectorHeat_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [sectorHeat,ite_eq_right hz]
      have hs := boundary_heat_weights_sum (qReal_gt_one q hq) (by exact_mod_cast pos_of_ne_zero hz)
      have hn := hs.summable.of_nonneg_of_le (fun n => norm_nonneg (heatSummand q t n))
          (heatSummand_norm q hq t)
      exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum (heatSummand_norm q hq t)
          hs.summable).trans_eq hs.tsum_eq)

include hq in
theorem sectorHeat_positive (t : ℝ≥0) (f : SectorL2 q) (hf : 0 ≤ f) :
    0 ≤ sectorHeat q t f := by
    by_cases hz : t = 0
    · subst t
      rw [sectorHeat_zero,ContinuousLinearMap.id_apply]
      exact hf
    · rw [sectorHeat_apply_tsum q hq t hz]
      apply tsum_nonneg
      intro n
      apply (Lp.coeFn_nonneg _).mp
      filter_upwards [Lp.coeFn_smul (boundaryHeatWeight (q : ℝ) t n) (cylinderAverage q n f),
          cylinderAverage_nonnegative q n f ((Lp.coeFn_nonneg _).mpr hf)] with x he hx
      rw [he]
      exact mul_nonneg (boundary_heat_weight_nonneg (qReal_gt_one q hq).le t.2 n) hx

include hq in
theorem sectorHeat_constants (t : ℝ≥0) (c : ℝ) :
    sectorHeat q t (cylinderL2 q 0 (fun _ => c)) = cylinderL2 q 0 (fun _ => c) := by
    by_cases hz : t = 0
    · subst t
      rw [sectorHeat_zero,ContinuousLinearMap.id_apply]
    · rw [sectorHeat_apply_tsum q hq t hz]
      simp only [cylinderAverage_preserves_constants]
      have h := boundary_heat_weights_sum (qReal_gt_one q hq) (by exact_mod_cast pos_of_ne_zero hz)
      calc
        _ = (∑' n, boundaryHeatWeight (q : ℝ) t n) • cylinderL2 q 0 (fun _ => c) :=
          h.summable.tsum_smul_const _
        _ = _ := (congrArg (fun r : ℝ => r • cylinderL2 q 0 (fun _ => c)) h.tsum_eq).trans (one_smul _ _)

def cylinderDetail (n : ℕ) : SectorL2 q →L[ℝ] SectorL2 q :=
    cylinderAverage q (n+1) - cylinderAverage q n

theorem cylinderAverage_detail_of_le {k n : ℕ} (h : k ≤ n) (f : SectorL2 q) :
    cylinderAverage q k (cylinderDetail q n f) = 0 := by
    change cylinderAverage q k (cylinderAverage q (n+1) f - cylinderAverage q n f) = 0
    rw [map_sub,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
        cylinderAverage_tower q (h.trans (Nat.le_succ n)),cylinderAverage_tower q h,sub_self]

theorem cylinderAverage_detail_of_succ_le {k n : ℕ} (h : n+1 ≤ k) (f : SectorL2 q) :
    cylinderAverage q k (cylinderDetail q n f) = cylinderDetail q n f := by
    change cylinderAverage q k (cylinderAverage q (n+1) f - cylinderAverage q n f) = _
    rw [map_sub,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
        cylinderAverage_tower_reverse q h,cylinderAverage_tower_reverse q ((Nat.le_succ n).trans h)]
    rfl

include hq in
theorem sectorHeat_detail (t : ℝ≥0) (n : ℕ) (f : SectorL2 q) :
    sectorHeat q t (cylinderDetail q n f) =
      boundaryHeatFactor t (boundaryRate (q : ℝ) n) • cylinderDetail q n f := by
    by_cases hz : t = 0
    · subst t
      rw [sectorHeat_zero,ContinuousLinearMap.id_apply,NNReal.coe_zero,boundary_heat_factor_one,one_smul]
    · rw [sectorHeat_apply_tsum q hq t hz]
      have hs := boundary_heat_weights_sum (qReal_gt_one q hq) (by exact_mod_cast pos_of_ne_zero hz)
      have hu := (ContinuousLinearMap.apply ℝ (SectorL2 q) (cylinderDetail q n f)).summable
          (heatSummand_summable q hq t hz)
      change Summable (fun k => boundaryHeatWeight (q : ℝ) t k •
          cylinderAverage q k (cylinderDetail q n f)) at hu
      rw [← hu.sum_add_tsum_nat_add (n+1)]
      have hzero : (∑ k ∈ Finset.range (n+1), boundaryHeatWeight (q : ℝ) t k •
          cylinderAverage q k (cylinderDetail q n f)) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [cylinderAverage_detail_of_le q (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),smul_zero]
      rw [hzero,zero_add]
      have htail : (fun k : ℕ => boundaryHeatWeight (q : ℝ) t (k+(n+1)) •
          cylinderAverage q (k+(n+1)) (cylinderDetail q n f)) =
          fun k => boundaryHeatWeight (q : ℝ) t (k+(n+1)) • cylinderDetail q n f := by
          funext k
          rw [cylinderAverage_detail_of_succ_le q (by omega : n+1 ≤ k+(n+1))]
      rw [htail]
      have ht := (summable_nat_add_iff (n+1)).mpr hs.summable
      calc
        _ = (∑' k, boundaryHeatWeight (q : ℝ) t (k+(n+1))) • cylinderDetail q n f :=
          ht.tsum_smul_const _
        _ = _ := by
          congr 1
          have he := hs.summable.sum_add_tsum_nat_add (n+1)
          rw [hs.tsum_eq] at he
          have h := boundary_heat_weights_telescope (q : ℝ) t (n+1)
          change _ + boundaryHeatFactor t (boundaryRate (q : ℝ) n) = 1 at h
          exact add_left_cancel (he.trans h.symm)


include hq in
theorem sectorHeat_base (t : ℝ≥0) (f : SectorL2 q) :
    sectorHeat q t (cylinderAverage q 0 f) = cylinderAverage q 0 f := by
    by_cases hz : t = 0
    · subst t
      rw [sectorHeat_zero,ContinuousLinearMap.id_apply]
    · rw [sectorHeat_apply_tsum q hq t hz]
      have h (n : ℕ) : cylinderAverage q n (cylinderAverage q 0 f) = cylinderAverage q 0 f :=
          DFunLike.congr_fun (cylinderAverage_tower_reverse q (Nat.zero_le n)) f
      simp only [h]
      have ht := boundary_heat_weights_sum (qReal_gt_one q hq) (by exact_mod_cast pos_of_ne_zero hz)
      calc
        _ = (∑' n, boundaryHeatWeight (q : ℝ) t n) • cylinderAverage q 0 f :=
          ht.summable.tsum_smul_const _
        _ = _ := (congrArg (fun r : ℝ => r • cylinderAverage q 0 f) ht.tsum_eq).trans (one_smul _ _)

theorem cylinderAverage_detail_decomposition (n : ℕ) (f : SectorL2 q) :
    cylinderAverage q n f = cylinderAverage q 0 f + ∑ k ∈ Finset.range n, cylinderDetail q k f := by
    induction n with
    | zero => rw [Finset.range_zero,Finset.sum_empty,add_zero]
    | succ n ih =>
        rw [Finset.sum_range_succ,← add_assoc,← ih]
        change _ = _ + (cylinderAverage q (n+1) f - cylinderAverage q n f)
        abel

include hq in
theorem sectorHeat_finite_decomposition (t : ℝ≥0) (n : ℕ) (f : SectorL2 q) :
    sectorHeat q t (cylinderAverage q n f) = cylinderAverage q 0 f +
      ∑ k ∈ Finset.range n, boundaryHeatFactor t (boundaryRate (q : ℝ) k) • cylinderDetail q k f := by
    rw [cylinderAverage_detail_decomposition q n f,map_add,map_sum,sectorHeat_base q hq]
    apply congrArg (cylinderAverage q 0 f + ·)
    exact Finset.sum_congr rfl (fun k _ => sectorHeat_detail q hq t k f)

include hq in
theorem sectorHeat_semigroup (s t : ℝ≥0) :
    sectorHeat q (s+t) = (sectorHeat q s).comp (sectorHeat q t) := by
    apply ContinuousLinearMap.ext
    intro f
    change sectorHeat q (s+t) f = sectorHeat q s (sectorHeat q t f)
    have hh (n : ℕ) : sectorHeat q (s+t) (cylinderAverage q n f) =
        sectorHeat q s (sectorHeat q t (cylinderAverage q n f)) := by
        rw [sectorHeat_finite_decomposition q hq,sectorHeat_finite_decomposition q hq t,
            map_add,map_sum,sectorHeat_base q hq]
        apply congrArg (cylinderAverage q 0 f + ·)
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul,sectorHeat_detail q hq,smul_smul,NNReal.coe_add,boundary_heat_factor_comp,mul_comm]
    have he := cylinderAverage_tendsto q f
    have ht := ((sectorHeat q s).continuous.tendsto (sectorHeat q t f)).comp
        (((sectorHeat q t).continuous.tendsto f).comp he)
    have hs := ((sectorHeat q (s+t)).continuous.tendsto f).comp he
    exact tendsto_nhds_unique hs (ht.congr (fun n => (hh n).symm))

include hq in
theorem sectorHeat_finite_continuous (n : ℕ) (f : SectorL2 q) :
    Continuous (fun t : ℝ≥0 => sectorHeat q t (cylinderAverage q n f)) := by
    have he := funext (fun t => sectorHeat_finite_decomposition q hq t n f)
    rw [he]
    apply continuous_const.add
    apply continuous_finsetSum
    intro k _
    have hc : Continuous (fun t : ℝ≥0 => boundaryHeatFactor t (boundaryRate (q : ℝ) k)) :=
      Real.continuous_exp.comp ((continuous_subtype_val.neg).mul continuous_const)
    exact hc.smul (continuous_const : Continuous (fun _ : ℝ≥0 => cylinderDetail q k f))

include hq in
theorem sectorHeat_strong_continuous (f : SectorL2 q) :
    Continuous (fun t : ℝ≥0 => sectorHeat q t f) := by
    have hu : TendstoUniformly (fun n : ℕ => fun t : ℝ≥0 =>
        sectorHeat q t (cylinderAverage q n f)) (fun t => sectorHeat q t f) atTop := by
        apply Metric.tendstoUniformly_iff.mpr
        intro ε hε
        filter_upwards [Metric.tendsto_atTop.mp (cylinderAverage_tendsto q f) ε hε |> eventually_atTop.mpr] with n hn t
        have hdist := (sectorHeat q t).dist_le_opNorm (cylinderAverage q n f) f
        rw [dist_comm]
        exact (hdist.trans (mul_le_of_le_one_left dist_nonneg (sectorHeat_contract q hq t))).trans_lt hn
    exact hu.continuous (Eventually.of_forall (fun n => sectorHeat_finite_continuous q hq n f)).frequently

end
end CL36Sector
