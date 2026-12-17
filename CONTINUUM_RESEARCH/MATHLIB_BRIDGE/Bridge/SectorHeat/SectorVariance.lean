import Bridge.SectorHeat.SectorAverages
import Bridge.SectorHeat.BoundaryHeat
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorVariance.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorVariance.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open MeasureTheory CNNAComparison Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CL36Sector

noncomputable section

variable (q : ℕ) [NeZero q]

def cylinderResidual (n : ℕ) : SectorL2 q →L[ℝ] SectorL2 q :=
    ContinuousLinearMap.id ℝ _ - cylinderAverage q n

theorem cylinderResidual_apply (n : ℕ) (f : SectorL2 q) :
    cylinderResidual q n f = f - cylinderAverage q n f := rfl

theorem cylinderResidual_contract (n : ℕ) (f : SectorL2 q) :
    ‖cylinderResidual q n f‖ ≤ ‖f‖ := by
    have hh := Metric.infDist_le_dist_of_mem (x := f)
        (show (0 : SectorL2 q) ∈ cylinderSpace q n from Submodule.zero_mem _)
    rw [← Submodule.dist_starProjection_eq_infDist,dist_zero_right,dist_eq_norm] at hh
    exact hh

theorem cylinderResidual_projection_commute (n m : ℕ) (f : SectorL2 q) :
    cylinderResidual q n (cylinderAverage q m f) = cylinderAverage q m (cylinderResidual q n f) := by
    rw [cylinderResidual_apply,cylinderResidual_apply,map_sub]
    rcases le_total n m with h | h
    · rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
        cylinderAverage_tower q h,cylinderAverage_tower_reverse q h]
    · rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
        cylinderAverage_tower_reverse q h,cylinderAverage_tower q h]

def cylinderVariance (n : ℕ) (f : SectorL2 q) : ℝ := ‖cylinderResidual q n f‖^2

theorem cylinderVariance_nonneg (n : ℕ) (f : SectorL2 q) : 0 ≤ cylinderVariance q n f :=
    sq_nonneg _

theorem cylinderVariance_cylinder_zero {n m : ℕ} (h : m ≤ n) (f : SectorL2 q)
    (hf : f ∈ cylinderSpace q m) : cylinderVariance q n f = 0 := by
    rw [cylinderVariance,cylinderResidual_apply,cylinderAverage_fixes q (cylinderSpace_le q h hf),
        sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]

def contractL2 {C : ℝ → ℝ} (hC : LipschitzWith 1 C) (h0 : C 0 = 0)
    (f : SectorL2 q) : SectorL2 q :=
    hC.compLp h0 f

theorem contractL2_cylinder {C : ℝ → ℝ} (hC : LipschitzWith 1 C) (h0 : C 0 = 0)
    (n : ℕ) (f : Prefix q n → ℝ) :
    contractL2 q hC h0 (cylinderL2 q n f) = cylinderL2 q n (C ∘ f) := by
    apply Lp.ext
    unfold contractL2
    filter_upwards [hC.coeFn_compLp h0 (cylinderL2 q n f),cylinderL2_ae q n f,
        cylinderL2_ae q n (C ∘ f)] with x he hf hg
    rw [he,hg,Function.comp_apply,Function.comp_apply,hf]

theorem contractL2_preserves_cylinder {C : ℝ → ℝ} (hC : LipschitzWith 1 C) (h0 : C 0 = 0)
    {n : ℕ} {f : SectorL2 q} (hf : f ∈ cylinderSpace q n) :
    contractL2 q hC h0 f ∈ cylinderSpace q n := by
    obtain ⟨g,hg⟩ := hf
    change cylinderL2 q n g = f at hg
    rw [← hg,contractL2_cylinder]
    exact ⟨C ∘ g,rfl⟩

theorem contractL2_variance {C : ℝ → ℝ} (hC : LipschitzWith 1 C) (h0 : C 0 = 0)
    (n : ℕ) (f : SectorL2 q) :
    cylinderVariance q n (contractL2 q hC h0 f) ≤ cylinderVariance q n f := by
    have hh := Metric.infDist_le_dist_of_mem (x := contractL2 q hC h0 f)
        (contractL2_preserves_cylinder q hC h0 (cylinderAverage_mem q n f))
    rw [← Submodule.dist_starProjection_eq_infDist,dist_eq_norm,dist_eq_norm] at hh
    have hl := hC.norm_compLp_sub_le h0 f (cylinderAverage q n f)
    rw [NNReal.coe_one,one_mul] at hl
    have he : ‖cylinderResidual q n (contractL2 q hC h0 f)‖ ≤ ‖cylinderResidual q n f‖ :=
      hh.trans hl
    exact pow_le_pow_left₀ (norm_nonneg _) he _

def formIncrement (n : ℕ) : ℝ :=
    match n with
    | 0 => boundaryRate (q : ℝ) 0
    | m+1 => boundaryRate (q : ℝ) (m+1) - boundaryRate (q : ℝ) m

theorem formIncrement_nonneg (n : ℕ) : 0 ≤ formIncrement q n := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    cases n with
    | zero => exact boundary_rate_nonneg hq 0
    | succ n => exact sub_nonneg.mpr (boundary_rate_mono hq (Nat.le_succ n))

omit [NeZero q] in
theorem formIncrement_telescope (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), formIncrement q k = boundaryRate (q : ℝ) n := by
    induction n with
    | zero => rw [Finset.sum_range_one]; rfl
    | succ n ih =>
        rw [Finset.sum_range_succ,ih]
        change _ + (_ - _) = _
        ring

def sectorFormEnergy (f : SectorL2 q) : ℝ≥0∞ :=
    ∑' n, ENNReal.ofReal (formIncrement q n * cylinderVariance q n f)

theorem sectorFormEnergy_normal_contraction {C : ℝ → ℝ}
    (hC : LipschitzWith 1 C) (h0 : C 0 = 0) (f : SectorL2 q) :
    sectorFormEnergy q (contractL2 q hC h0 f) ≤ sectorFormEnergy q f := by
    apply ENNReal.tsum_le_tsum
    intro n
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (contractL2_variance q hC h0 n f)
        (formIncrement_nonneg q n))

end
end CL36Sector
