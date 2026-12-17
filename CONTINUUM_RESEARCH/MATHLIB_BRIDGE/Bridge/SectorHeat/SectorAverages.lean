import Bridge.SectorHeat.SectorCylinders
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorAverages.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorAverages.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace CL36Sector

noncomputable section

variable (q : ℕ) [NeZero q]

def cylinderLinear (n : ℕ) : (Prefix q n → ℝ) →ₗ[ℝ] SectorL2 q where
    toFun := cylinderL2 q n
    map_add' f g := by
        unfold cylinderL2
        rw [← map_add]
        congr 1
    map_smul' c f := by
        unfold cylinderL2
        rw [← map_smul]
        congr 1

def cylinderSpace (n : ℕ) : Submodule ℝ (SectorL2 q) := (cylinderLinear q n).range

instance cylinderSpaceFinite (n : ℕ) : FiniteDimensional ℝ (cylinderSpace q n) :=
    LinearMap.finiteDimensional_range (cylinderLinear q n)

theorem cylinderSpace_le {n m : ℕ} (h : n ≤ m) : cylinderSpace q n ≤ cylinderSpace q m := by
    rintro _ ⟨f,rfl⟩
    refine ⟨fun a => f (prefixTruncate q h a),?_⟩
    change cylinderL2 q m _ = cylinderL2 q n f
    unfold cylinderL2
    rw [cylinderFunction_refine]

def cylinderAverage (n : ℕ) : SectorL2 q →L[ℝ] SectorL2 q :=
    (cylinderSpace q n).starProjection

theorem cylinderAverage_contract (n : ℕ) : ‖cylinderAverage q n‖ ≤ 1 :=
    (cylinderSpace q n).starProjection_norm_le

theorem cylinderAverage_mem (n : ℕ) (f : SectorL2 q) :
    cylinderAverage q n f ∈ cylinderSpace q n := (cylinderSpace q n).starProjection_apply_mem f

theorem cylinderAverage_fixes {n : ℕ} {f : SectorL2 q} (hf : f ∈ cylinderSpace q n) :
    cylinderAverage q n f = f := Submodule.starProjection_eq_self_iff.mpr hf

theorem cylinderAverage_symmetric (n : ℕ) (f g : SectorL2 q) :
    inner ℝ (cylinderAverage q n f) g = inner ℝ f (cylinderAverage q n g) :=
    Submodule.inner_starProjection_left_eq_right (cylinderSpace q n) f g

theorem cylinderAverage_tower {n m : ℕ} (h : n ≤ m) :
    (cylinderAverage q n).comp (cylinderAverage q m) = cylinderAverage q n :=
    Submodule.starProjection_comp_starProjection_of_le (cylinderSpace_le q h)

theorem cylinderAverage_tower_reverse {n m : ℕ} (h : n ≤ m) :
    (cylinderAverage q m).comp (cylinderAverage q n) = cylinderAverage q n :=
    ContinuousLinearMap.ext fun f =>
        cylinderAverage_fixes q (cylinderSpace_le q h (cylinderAverage_mem q n f))

theorem cylinderAverage_tendsto (f : SectorL2 q) :
    Tendsto (fun n => cylinderAverage q n f) atTop (𝓝 f) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨w,⟨n,g,hg⟩,hd⟩ := Metric.mem_closure_iff.mp (cylinderL2_dense q f) ε hε
    refine ⟨n,fun m hm => ?_⟩
    have hw : w ∈ cylinderSpace q m := cylinderSpace_le q hm ⟨g,hg⟩
    have hmin := Metric.infDist_le_dist_of_mem (x := f) hw
    rw [← Submodule.dist_starProjection_eq_infDist] at hmin
    change dist f (cylinderAverage q m f) ≤ dist f w at hmin
    rw [dist_comm]
    exact hmin.trans_lt hd

def cellIndicator {n : ℕ} (a : Prefix q n) : SectorL2 q :=
    cylinderL2 q n (fun b => if b = a then 1 else 0)

theorem cellIndicator_eq {n : ℕ} (a : Prefix q n) :
    cellIndicator q a = indicatorConstLp 2 (measurable_prefixCell q a)
        (measure_ne_top (sectorMeasure q) _) (1 : ℝ) := by
    apply Lp.ext
    unfold cellIndicator
    have hi : ((indicatorConstLp 2 (measurable_prefixCell q a)
        (measure_ne_top (sectorMeasure q) _) (1 : ℝ) : SectorL2 q) : Path q → ℝ)
        =ᵐ[sectorMeasure q] (prefixCell q a).indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [cylinderL2_ae q n (fun b => if b = a then 1 else 0),hi] with x hx hy
    rw [hx,hy]
    by_cases h : restrictPrefix q n x = a
    · rw [ite_eq_left h,Set.indicator_of_mem (show x ∈ prefixCell q a from h)]
    · rw [ite_eq_right h,Set.indicator_of_notMem (show x ∉ prefixCell q a from h)]

theorem cellIndicator_integral {n : ℕ} (a : Prefix q n) (f : SectorL2 q) :
    inner ℝ (cellIndicator q a) f = ∫ x in prefixCell q a, f x ∂sectorMeasure q := by
    rw [cellIndicator_eq,L2.inner_indicatorConstLp_one]

def cellMeanTable (n : ℕ) (f : SectorL2 q) (a : Prefix q n) : ℝ :=
    (q : ℝ)^n * ∫ x in prefixCell q a, f x ∂sectorMeasure q

theorem cylinderAverage_formula (n : ℕ) (f : SectorL2 q) :
    cylinderAverage q n f = cylinderL2 q n (cellMeanTable q n f) := by
    obtain ⟨g,hg⟩ := cylinderAverage_mem q n f
    change cylinderL2 q n g = cylinderAverage q n f at hg
    suffices he : g = cellMeanTable q n f by rw [he] at hg; exact hg.symm
    funext a
    have ha : cellIndicator q a ∈ cylinderSpace q n :=
        ⟨fun b => if b = a then 1 else 0,rfl⟩
    have he := cylinderAverage_symmetric q n (cellIndicator q a) f
    rw [cylinderAverage_fixes q ha,← hg] at he
    nth_rw 2 [cellIndicator] at he
    rw [cylinderL2_inner,cellIndicator_integral] at he
    have hs : (∑ b : Prefix q n, (if b = a then (1 : ℝ) else 0) * g b) = g a := by
        rw [Finset.sum_eq_single a]
        · rw [ite_eq_left rfl,one_mul]
        · intro b _ hb
          rw [ite_eq_right hb,zero_mul]
        · intro hm
          exact (hm (Finset.mem_univ _)).elim
    rw [hs] at he
    have hq : (q : ℝ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne q))
    unfold cellMeanTable
    rw [he,← mul_assoc,mul_inv_cancel₀ hq,one_mul]

theorem cylinderAverage_nonnegative (n : ℕ) (f : SectorL2 q)
    (hf : ∀ᵐ x ∂sectorMeasure q, 0 ≤ f x) :
    ∀ᵐ x ∂sectorMeasure q, 0 ≤ cylinderAverage q n f x := by
    rw [cylinderAverage_formula]
    filter_upwards [cylinderL2_ae q n (cellMeanTable q n f)] with x hx
    rw [hx]
    exact mul_nonneg (by positivity) (integral_nonneg_of_ae
        (ae_restrict_of_ae hf))

theorem cylinderAverage_preserves_constants (n : ℕ) (c : ℝ) :
    cylinderAverage q n (cylinderL2 q 0 (fun _ => c)) = cylinderL2 q 0 (fun _ => c) :=
    cylinderAverage_fixes q (cylinderSpace_le q (Nat.zero_le n) ⟨_,rfl⟩)

end
end CL36Sector
