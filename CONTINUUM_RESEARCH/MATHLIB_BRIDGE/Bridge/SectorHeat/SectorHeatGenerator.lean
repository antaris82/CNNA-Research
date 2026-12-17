import Bridge.SectorHeat.SectorGenerator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorHeatGenerator.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorHeatGenerator.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open MeasureTheory CNNAComparison Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CL36Sector

noncomputable section

variable (q : ℕ) [NeZero q] (hq : 2 ≤ q)

include hq in
theorem sectorHeat_commute_average (t : ℝ≥0) (n : ℕ) (f : SectorL2 q) :
    cylinderAverage q n (sectorHeat q t f) = sectorHeat q t (cylinderAverage q n f) := by
    by_cases hz : t = 0
    · subst t
      rw [sectorHeat_zero,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply]
    · rw [sectorHeat_apply_tsum q hq t hz,sectorHeat_apply_tsum q hq t hz]
      have hs := (ContinuousLinearMap.apply ℝ (SectorL2 q) f).summable (heatSummand_summable q hq t hz)
      change Summable (fun k => boundaryHeatWeight (q : ℝ) t k • cylinderAverage q k f) at hs
      rw [(cylinderAverage q n).map_tsum hs]
      apply tsum_congr
      intro k
      rw [map_smul]
      congr 1
      rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply]
      rcases le_total n k with h | h
      · rw [cylinderAverage_tower q h,cylinderAverage_tower_reverse q h]
      · rw [cylinderAverage_tower_reverse q h,cylinderAverage_tower q h]

include hq in
theorem sectorHeat_commute_detail (t : ℝ≥0) (n : ℕ) (f : SectorL2 q) :
    cylinderDetail q n (sectorHeat q t f) =
      boundaryHeatFactor t (boundaryRate (q : ℝ) n) • cylinderDetail q n f := by
    rw [← sectorHeat_detail q hq]
    change cylinderAverage q (n+1) (sectorHeat q t f) - cylinderAverage q n (sectorHeat q t f) =
      sectorHeat q t (cylinderAverage q (n+1) f - cylinderAverage q n f)
    rw [map_sub,sectorHeat_commute_average q hq,sectorHeat_commute_average q hq]

def heatSlope (l t : ℝ) : ℝ := t⁻¹ * (boundaryHeatFactor t l - 1)

theorem heatSlope_tendsto (l : ℝ) : Tendsto (heatSlope l) (𝓝[Set.Ioi 0] 0) (𝓝 (-l)) := by
    have h : HasDerivAt (fun t : ℝ => boundaryHeatFactor t l) (-l) 0 := by
        unfold boundaryHeatFactor
        simpa only [Pi.neg_apply,id_eq,neg_zero,zero_mul,Real.exp_zero,one_mul,neg_one_mul] using
          (((hasDerivAt_id (0 : ℝ)).neg.mul_const l).exp)
    have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left
      (nhdsWithin_mono _ (fun x hx => Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)))
    refine ht.congr (fun t => ?_)
    rw [slope_def_field,sub_zero,boundary_heat_factor_one,heatSlope,div_eq_mul_inv,mul_comm]

theorem heatSlope_le (l t : ℝ) (hl : 0 ≤ l) (ht : 0 < t) : |heatSlope l t| ≤ l := by
    have he := Real.add_one_le_exp (-t*l)
    have hu := boundary_heat_factor_le_one ht.le hl
    have hd : boundaryHeatFactor t l - 1 ≤ 0 := sub_nonpos.mpr hu
    have hf : -t*l ≤ boundaryHeatFactor t l - 1 := by exact le_sub_iff_add_le.mpr he
    rw [heatSlope,abs_mul,abs_of_nonneg (inv_nonneg.mpr ht.le),abs_of_nonpos hd]
    calc
      _ ≤ t⁻¹ * (t*l) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)
      _ = l := by rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]

def sectorHeatSlope (f : SectorL2 q) (t : ℝ) : SectorL2 q :=
    t⁻¹ • (sectorHeat q t.toNNReal f - f)

include hq in
theorem sectorHeatSlope_base (f : SectorL2 q) (t : ℝ) :
    cylinderAverage q 0 (sectorHeatSlope q f t) = 0 := by
    rw [sectorHeatSlope,map_smul,map_sub,sectorHeat_commute_average q hq,sectorHeat_base q hq,
        sub_self,smul_zero]

include hq in
theorem sectorHeatSlope_detail (f : SectorL2 q) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    cylinderDetail q n (sectorHeatSlope q f t) =
      heatSlope (boundaryRate (q : ℝ) n) t • cylinderDetail q n f := by
    rw [sectorHeatSlope,map_smul,map_sub,sectorHeat_commute_detail q hq,Real.coe_toNNReal _ ht.le]
    let v := cylinderDetail q n f
    let a := boundaryHeatFactor t (boundaryRate (q : ℝ) n)
    calc
      _ = t⁻¹ • (a • v - (1:ℝ) • v) := by rw [one_smul]
      _ = _ := by rw [← sub_smul,smul_smul]; rfl

include hq in
theorem generatorGraph_is_heat_derivative {f g : SectorL2 q}
    (hg : (f,g) ∈ generatorGraph q) :
    Tendsto (sectorHeatSlope q f) (𝓝[Set.Ioi 0] 0) (𝓝 (-g)) := by
    let l (n : ℕ) := boundaryRate (q : ℝ) n
    have hl (n : ℕ) : 0 ≤ l n :=
      boundary_rate_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) n
    have hs : Summable (fun n => (l n)^2 * ‖cylinderDetail q n f‖^2) :=
      (generatorGraph_domain q f).mp ⟨g,hg⟩
    let e (t : ℝ) (n : ℕ) := ‖(heatSlope (l n) t + l n) • cylinderDetail q n f‖^2
    have he (n : ℕ) : Tendsto (fun t => e t n) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have hh := (heatSlope_tendsto (l n)).add
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => l n) (𝓝[Set.Ioi 0] 0) (𝓝 (l n)))
      rw [neg_add_cancel] at hh
      have ht := hh.smul (tendsto_const_nhds (x := cylinderDetail q n f))
      rw [zero_smul] at ht
      simpa only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),Function.comp_apply,e] using (tendsto_norm.comp ht).pow 2
    have hb (t : ℝ) (ht : 0 < t) (n : ℕ) : ‖e t n‖ ≤ 4*((l n)^2 * ‖cylinderDetail q n f‖^2) := by
      have hh : |heatSlope (l n) t + l n| ≤ 2*l n := by
        calc
          _ ≤ |heatSlope (l n) t| + |l n| := abs_add_le _ _
          _ ≤ _ := by rw [abs_of_nonneg (hl n)]; linarith [heatSlope_le _ _ (hl n) ht]
      dsimp only [e]
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_smul,Real.norm_eq_abs,mul_pow]
      calc
        _ ≤ (2*l n)^2 * ‖cylinderDetail q n f‖^2 := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hh _) (sq_nonneg _)
        _ = _ := by ring
    have hsum := tendsto_tsum_of_dominated_convergence (hs.mul_left 4) he
      (eventually_nhdsWithin_of_forall (fun t ht => hb t ht))
    rw [tsum_zero] at hsum
    have hsq (t : ℝ) (ht : 0 < t) : ‖sectorHeatSlope q f t - (-g)‖^2 = ∑' n, e t n := by
      rw [sub_neg_eq_add]
      let y := sectorHeatSlope q f t + g
      have hzero : cylinderAverage q 0 y = 0 := by
          unfold y
          rw [map_add,sectorHeatSlope_base q hq,hg.1,add_zero]
      have hy := (cylinderDetail_sumsq q y).tsum_eq
      rw [hzero,sub_zero] at hy
      change ‖y‖^2 = _
      rw [← hy]
      apply tsum_congr
      intro n
      change ‖cylinderDetail q n (sectorHeatSlope q f t + g)‖^2 = _
      rw [map_add,sectorHeatSlope_detail q hq f n t ht,hg.2 n,← add_smul]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := (Real.continuous_sqrt.tendsto 0).comp hsum
    rw [Real.sqrt_zero] at h
    apply h.congr'
    exact eventually_nhdsWithin_of_forall (fun t ht => by
      change Real.sqrt (∑' n, e t n) = _
      rw [← hsq t ht,Real.sqrt_sq (norm_nonneg _)])

include hq in
theorem heat_derivative_is_generatorGraph {f g : SectorL2 q}
    (hg : Tendsto (sectorHeatSlope q f) (𝓝[Set.Ioi 0] 0) (𝓝 (-g))) :
    (f,g) ∈ generatorGraph q := by
    have hn : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
    constructor
    · have h := ((cylinderAverage q 0).continuous.tendsto (-g)).comp hg
      have h0 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : SectorL2 q))
          (𝓝[Set.Ioi 0] 0) (𝓝 0)).congr (fun t => (sectorHeatSlope_base q hq f t).symm)
      have he := tendsto_nhds_unique h h0
      rw [map_neg,neg_eq_zero] at he
      exact he
    · intro n
      have h := ((cylinderDetail q n).continuous.tendsto (-g)).comp hg
      have he := (heatSlope_tendsto (boundaryRate (q : ℝ) n)).smul
          (tendsto_const_nhds (x := cylinderDetail q n f))
      have ht := he.congr' (eventually_nhdsWithin_of_forall (fun t ht =>
        (sectorHeatSlope_detail q hq f n t ht).symm))
      have h' := tendsto_nhds_unique h ht
      rw [map_neg,neg_smul,neg_inj] at h'
      exact h'

end
end CL36Sector
