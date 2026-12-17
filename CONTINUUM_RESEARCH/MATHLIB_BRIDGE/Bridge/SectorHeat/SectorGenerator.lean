import Bridge.SectorHeat.SectorSpectrum
import Mathlib.Analysis.InnerProductSpace.Subspace
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorGenerator.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorGenerator.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open MeasureTheory CNNAComparison Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CL36Sector

noncomputable section

variable (q : ℕ) [NeZero q]

theorem cylinderDetail_symmetric (n : ℕ) (f g : SectorL2 q) :
    inner ℝ (cylinderDetail q n f) g = inner ℝ f (cylinderDetail q n g) := by
    change inner ℝ (cylinderAverage q (n+1) f - cylinderAverage q n f) g =
      inner ℝ f (cylinderAverage q (n+1) g - cylinderAverage q n g)
    rw [inner_sub_left,inner_sub_right,cylinderAverage_symmetric,cylinderAverage_symmetric]

theorem cylinderDetail_product (i j : ℕ) (f : SectorL2 q) :
    cylinderDetail q i (cylinderDetail q j f) = if i = j then cylinderDetail q j f else 0 := by
    change cylinderAverage q (i+1) (cylinderDetail q j f) -
      cylinderAverage q i (cylinderDetail q j f) = _
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [cylinderAverage_detail_of_le q (by omega : i+1 ≤ j),
          cylinderAverage_detail_of_le q hij.le,sub_self,ite_eq_right hij.ne]
    · rw [cylinderAverage_detail_of_succ_le q (le_refl _),cylinderAverage_detail_of_le q (le_refl _),
          sub_zero,ite_eq_left rfl]
    · rw [cylinderAverage_detail_of_succ_le q (by omega : j+1 ≤ i+1),
          cylinderAverage_detail_of_succ_le q (by omega : j+1 ≤ i),sub_self,ite_eq_right hij.ne']

def detailSpace (n : ℕ) : Submodule ℝ (SectorL2 q) :=
    (cylinderDetail q n).kerᗮ

theorem cylinderDetail_mem_range (n : ℕ) (f : SectorL2 q) :
    cylinderDetail q n f ∈ detailSpace q n := by
    intro g hg
    change cylinderDetail q n g = 0 at hg
    rw [← cylinderDetail_symmetric, hg,inner_zero_left]

private theorem detailSpace_eq_range (n : ℕ) :
    detailSpace q n = (cylinderDetail q n).range := by
    apply le_antisymm
    · intro f hf
      refine ⟨f,?_⟩
      have hh : f - cylinderDetail q n f ∈ (cylinderDetail q n).ker := by
        change cylinderDetail q n (f - cylinderDetail q n f) = 0
        rw [map_sub,cylinderDetail_product,ite_eq_left rfl,sub_self]
      have horth : inner ℝ (f - cylinderDetail q n f) f = 0 := hf _ hh
      have hh2 : inner ℝ (f - cylinderDetail q n f) (cylinderDetail q n f) = 0 :=
        cylinderDetail_mem_range q n f _ hh
      have hz : inner ℝ (f - cylinderDetail q n f) (f - cylinderDetail q n f) = 0 := by
        rw [inner_sub_right,horth,hh2,sub_self]
      exact (sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hz)).symm
    · rintro _ ⟨f,rfl⟩
      exact cylinderDetail_mem_range q n f

theorem cylinderDetail_orthogonalFamily :
    OrthogonalFamily ℝ (fun n => detailSpace q n) (fun n => (detailSpace q n).subtypeₗᵢ) := by
    intro i j hij u v
    have hu : (u : SectorL2 q) ∈ (cylinderDetail q i).range := detailSpace_eq_range q i ▸ u.2
    have hv : (v : SectorL2 q) ∈ (cylinderDetail q j).range := detailSpace_eq_range q j ▸ v.2
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hv
    change inner ℝ (u : SectorL2 q) (v : SectorL2 q) = 0
    rw [← hx,← hy]
    change inner ℝ (cylinderDetail q i x) (cylinderDetail q j y) = 0
    rw [cylinderDetail_symmetric,cylinderDetail_product,ite_eq_right hij,inner_zero_right]

theorem cylinderDetail_total {f g : SectorL2 q}
    (h0 : cylinderAverage q 0 f = cylinderAverage q 0 g)
    (h : ∀ n, cylinderDetail q n f = cylinderDetail q n g) : f = g := by
    have he (n : ℕ) : cylinderAverage q n f = cylinderAverage q n g := by
        rw [cylinderAverage_detail_decomposition q n f,cylinderAverage_detail_decomposition q n g,h0]
        simp only [h]
    exact tendsto_nhds_unique (cylinderAverage_tendsto q f)
      ((cylinderAverage_tendsto q g).congr (fun n => (he n).symm))

theorem cylinderDetail_sumsq (f : SectorL2 q) :
    HasSum (fun n : ℕ => ‖cylinderDetail q n f‖^2) (‖f - cylinderAverage q 0 f‖^2) := by
    simpa only [Nat.zero_add,cylinderVariance,cylinderResidual_apply] using
      cylinderVariance_tail_hasSum q 0 f

def generatorGraph : Set (SectorL2 q × SectorL2 q) := {x |
    cylinderAverage q 0 x.2 = 0 ∧
      ∀ n, cylinderDetail q n x.2 = boundaryRate (q : ℝ) n • cylinderDetail q n x.1}

theorem generatorGraph_closed : IsClosed (generatorGraph q) := by
    have he : generatorGraph q =
      {x | cylinderAverage q 0 x.2 = 0} ∩
        ⋂ n : ℕ, {x | cylinderDetail q n x.2 =
          boundaryRate (q : ℝ) n • cylinderDetail q n x.1} := by
        ext x
        rw [Set.mem_inter_iff,Set.mem_iInter]
        rfl
    rw [he]
    apply IsClosed.inter
    · exact isClosed_eq ((cylinderAverage q 0).continuous.comp continuous_snd) continuous_const
    · apply isClosed_iInter
      intro n
      have hc : Continuous (fun _ : SectorL2 q × SectorL2 q => boundaryRate (q : ℝ) n) :=
          continuous_const
      exact isClosed_eq ((cylinderDetail q n).continuous.comp continuous_snd)
          (hc.smul ((cylinderDetail q n).continuous.comp continuous_fst))

theorem generatorGraph_unique {f g h : SectorL2 q} (hg : (f,g) ∈ generatorGraph q)
    (hh : (f,h) ∈ generatorGraph q) : g = h :=
    cylinderDetail_total q (hg.1.trans hh.1.symm) (fun n => (hg.2 n).trans (hh.2 n).symm)

theorem generatorGraph_domain (f : SectorL2 q) :
    (∃ g : SectorL2 q, (f,g) ∈ generatorGraph q) ↔
      Summable (fun n => (boundaryRate (q : ℝ) n)^2 * ‖cylinderDetail q n f‖^2) := by
    have hnorm (n : ℕ) :
        ‖boundaryRate (q : ℝ) n • cylinderDetail q n f‖^2 =
          (boundaryRate (q : ℝ) n)^2 * ‖cylinderDetail q n f‖^2 := by
        rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    constructor
    · rintro ⟨g,hg⟩
      refine (cylinderDetail_sumsq q g).summable.congr (fun n => ?_)
      rw [hg.2 n,hnorm]
    · intro hf
      let F (n : ℕ) : detailSpace q n := ⟨boundaryRate (q : ℝ) n • cylinderDetail q n f,
        Submodule.smul_mem _ _ (cylinderDetail_mem_range q n f)⟩
      have hs : Summable (fun n => boundaryRate (q : ℝ) n • cylinderDetail q n f) := by
        apply ((cylinderDetail_orthogonalFamily q).summable_iff_norm_sq_summable F).mpr
        exact hf.congr (fun n => (hnorm n).symm)
      refine ⟨∑' n, boundaryRate (q : ℝ) n • cylinderDetail q n f,?_⟩
      constructor
      · rw [(cylinderAverage q 0).map_tsum hs]
        have he (n : ℕ) : cylinderAverage q 0 (boundaryRate (q : ℝ) n • cylinderDetail q n f) = 0 := by
          rw [map_smul,cylinderAverage_detail_of_le q (Nat.zero_le n),smul_zero]
        simp only [he,tsum_zero]
      · intro n
        rw [(cylinderDetail q n).map_tsum hs]
        have he (k : ℕ) : cylinderDetail q n (boundaryRate (q : ℝ) k • cylinderDetail q k f) =
            if k = n then boundaryRate (q : ℝ) n • cylinderDetail q n f else 0 := by
          rw [map_smul,cylinderDetail_product]
          by_cases h : k = n
          · subst k
            rw [ite_eq_left rfl,ite_eq_left rfl]
          · rw [ite_eq_right (Ne.symm h),ite_eq_right h,smul_zero]
        simp only [he,tsum_ite_eq]


theorem cylinderDetail_commute_average (n m : ℕ) (f : SectorL2 q) :
    cylinderDetail q n (cylinderAverage q m f) = cylinderAverage q m (cylinderDetail q n f) := by
    change cylinderAverage q (n+1) (cylinderAverage q m f) -
      cylinderAverage q n (cylinderAverage q m f) = cylinderAverage q m
        (cylinderAverage q (n+1) f - cylinderAverage q n f)
    rw [map_sub]
    have he (k : ℕ) : cylinderAverage q k (cylinderAverage q m f) =
        cylinderAverage q m (cylinderAverage q k f) := by
      rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply]
      rcases le_total k m with h | h
      · rw [cylinderAverage_tower q h,cylinderAverage_tower_reverse q h]
      · rw [cylinderAverage_tower_reverse q h,cylinderAverage_tower q h]
    rw [he,he]

theorem generatorGraph_project (m : ℕ) {f g : SectorL2 q} (h : (f,g) ∈ generatorGraph q) :
    (cylinderAverage q m f,cylinderAverage q m g) ∈ generatorGraph q := by
    constructor
    · change cylinderAverage q 0 (cylinderAverage q m g) = 0
      rw [← ContinuousLinearMap.comp_apply,cylinderAverage_tower q (Nat.zero_le m)]
      exact h.1
    · intro n
      change cylinderDetail q n (cylinderAverage q m g) =
          boundaryRate (q : ℝ) n • cylinderDetail q n (cylinderAverage q m f)
      rw [cylinderDetail_commute_average,cylinderDetail_commute_average,h.2 n,map_smul]

theorem generatorGraph_core :
    closure {x : SectorL2 q × SectorL2 q | x ∈ generatorGraph q ∧
        ∃ n, x.1 ∈ cylinderSpace q n ∧ x.2 ∈ cylinderSpace q n} = generatorGraph q := by
    apply Set.Subset.antisymm
    · exact closure_minimal (fun x hx => hx.1) (generatorGraph_closed q)
    · rintro ⟨f,g⟩ hfg
      apply isClosed_closure.mem_of_tendsto
          ((cylinderAverage_tendsto q f).prodMk_nhds (cylinderAverage_tendsto q g))
      exact Eventually.of_forall (fun n => subset_closure
          ⟨generatorGraph_project q n hfg,n,cylinderAverage_mem q n f,cylinderAverage_mem q n g⟩)


theorem generatorGraph_base_test (f : SectorL2 q) :
    (cylinderAverage q 0 f,0) ∈ generatorGraph q := by
    constructor
    · exact (cylinderAverage q 0).map_zero
    · intro n
      change cylinderDetail q n 0 = boundaryRate (q : ℝ) n •
          cylinderDetail q n (cylinderAverage q 0 f)
      rw [map_zero,cylinderDetail_commute_average,
          cylinderAverage_detail_of_le q (Nat.zero_le n),smul_zero]

theorem generatorGraph_detail_test (n : ℕ) (f : SectorL2 q) :
    (cylinderDetail q n f,boundaryRate (q : ℝ) n • cylinderDetail q n f) ∈ generatorGraph q := by
    constructor
    · change cylinderAverage q 0 (boundaryRate (q : ℝ) n • cylinderDetail q n f) = 0
      rw [map_smul,cylinderAverage_detail_of_le q (Nat.zero_le n),smul_zero]
    · intro k
      change cylinderDetail q k (boundaryRate (q : ℝ) n • cylinderDetail q n f) =
          boundaryRate (q : ℝ) k • cylinderDetail q k (cylinderDetail q n f)
      rw [map_smul,cylinderDetail_product]
      by_cases h : k = n
      · subst k
        rfl
      · rw [ite_eq_right h,smul_zero,smul_zero]

theorem generatorGraph_symmetric {f g x y : SectorL2 q}
    (hfg : (f,g) ∈ generatorGraph q) (hxy : (x,y) ∈ generatorGraph q) :
    inner ℝ g x = inner ℝ f y := by
    have h0 : inner ℝ g (cylinderAverage q 0 x) = inner ℝ f (cylinderAverage q 0 y) := by
      have hg0 : cylinderAverage q 0 g = 0 := hfg.1
      have hy0 : cylinderAverage q 0 y = 0 := hxy.1
      calc
        _ = inner ℝ (cylinderAverage q 0 g) x := (cylinderAverage_symmetric q 0 g x).symm
        _ = 0 := by rw [hg0,inner_zero_left]
        _ = _ := by rw [hy0,inner_zero_right]
    have hn (n : ℕ) : inner ℝ g (cylinderDetail q n x) = inner ℝ f (cylinderDetail q n y) := by
      have hg' : cylinderDetail q n g = boundaryRate (q : ℝ) n • cylinderDetail q n f := hfg.2 n
      have hy' : cylinderDetail q n y = boundaryRate (q : ℝ) n • cylinderDetail q n x := hxy.2 n
      calc
        _ = inner ℝ (cylinderDetail q n g) x := (cylinderDetail_symmetric q n g x).symm
        _ = boundaryRate (q : ℝ) n * inner ℝ (cylinderDetail q n f) x := by rw [hg',real_inner_smul_left]
        _ = _ := by rw [hy',real_inner_smul_right,cylinderDetail_symmetric]
    have he (m : ℕ) : inner ℝ g (cylinderAverage q m x) = inner ℝ f (cylinderAverage q m y) := by
      rw [cylinderAverage_detail_decomposition q m x,cylinderAverage_detail_decomposition q m y,
          inner_add_right,inner_add_right,h0,inner_sum,inner_sum]
      exact congrArg _ (Finset.sum_congr rfl (fun n _ => hn n))
    have hg := ((continuous_const.inner continuous_id : Continuous (fun z : SectorL2 q => inner ℝ g z)).tendsto x).comp
      (cylinderAverage_tendsto q x)
    have hf := ((continuous_const.inner continuous_id : Continuous (fun z : SectorL2 q => inner ℝ f z)).tendsto y).comp
      (cylinderAverage_tendsto q y)
    exact tendsto_nhds_unique hg (hf.congr (fun m => (he m).symm))

theorem generatorGraph_selfAdjointCriterion (f g : SectorL2 q) :
    (f,g) ∈ generatorGraph q ↔
      ∀ x y, (x,y) ∈ generatorGraph q → inner ℝ f y = inner ℝ g x := by
    constructor
    · exact fun h x y hxy => (generatorGraph_symmetric q h hxy).symm
    · intro h
      constructor
      · change cylinderAverage q 0 g = 0
        apply ext_inner_right (𝕜 := ℝ)
        intro f'
        have hb := h (cylinderAverage q 0 f') 0 (generatorGraph_base_test q f')
        rw [← cylinderAverage_symmetric,inner_zero_right] at hb
        rw [← hb,inner_zero_left]
      · intro n
        apply ext_inner_right (𝕜 := ℝ)
        intro f'
        have hb := h (cylinderDetail q n f') (boundaryRate (q : ℝ) n • cylinderDetail q n f')
          (generatorGraph_detail_test q n f')
        rw [real_inner_smul_right,← cylinderDetail_symmetric,← cylinderDetail_symmetric] at hb
        rw [real_inner_smul_left]
        exact hb.symm

end
end CL36Sector
