import Bridge.SectorHeat.SectorVariance
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Sqrt
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorForm.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorForm.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open MeasureTheory CNNAComparison Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CL36Sector

noncomputable section

variable (q : ℕ) [NeZero q]

abbrev FormCoordinates := lp (fun _ : ℕ => SectorL2 q) 2

def formCoordinate (n : ℕ) : SectorL2 q →L[ℝ] SectorL2 q :=
    Real.sqrt (formIncrement q n) • cylinderResidual q n

theorem formCoordinate_sq (n : ℕ) (f : SectorL2 q) :
    ‖formCoordinate q n f‖^2 = formIncrement q n * cylinderVariance q n f := by
    change ‖Real.sqrt (formIncrement q n) • cylinderResidual q n f‖^2 = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
        Real.sq_sqrt (formIncrement_nonneg q n),cylinderVariance]

def formGraph : Submodule ℝ (SectorL2 q × FormCoordinates q) where
    carrier := {x | ∀ n, x.2 n = formCoordinate q n x.1}
    zero_mem' := by
        intro n
        change (0 : SectorL2 q) = formCoordinate q n 0
        rw [map_zero]
    add_mem' {x y} hx hy := by
        intro n
        change x.2 n + y.2 n = formCoordinate q n (x.1 + y.1)
        rw [map_add,hx n,hy n]
    smul_mem' c x hx := by
        intro n
        change c • x.2 n = formCoordinate q n (c • x.1)
        rw [map_smul,hx n]

theorem formGraph_closed : IsClosed (formGraph q : Set (SectorL2 q × FormCoordinates q)) := by
    have he : (formGraph q : Set (SectorL2 q × FormCoordinates q)) =
        ⋂ n : ℕ, {x | x.2 n = formCoordinate q n x.1} := by
        ext x
        change (∀ n, x.2 n = formCoordinate q n x.1) ↔ _
        rw [Set.mem_iInter]
        rfl
    rw [he]
    apply isClosed_iInter
    intro n
    exact isClosed_eq ((lp.evalCLM ℝ _ 2 n).continuous.comp continuous_snd)
        ((formCoordinate q n).continuous.comp continuous_fst)

theorem formGraph_complete : CompleteSpace (formGraph q) := (formGraph_closed q).completeSpace_coe

theorem formGraph_unique {f : SectorL2 q} {u v : FormCoordinates q}
    (hu : (f,u) ∈ formGraph q) (hv : (f,v) ∈ formGraph q) : u = v := by
    apply lp.ext
    funext n
    exact (hu n).trans (hv n).symm

theorem formGraph_energy (x : formGraph q) :
    sectorFormEnergy q x.1.1 = ENNReal.ofReal (‖x.1.2‖^2) := by
    have hs := lp.hasSum_norm (E := fun _ : ℕ => SectorL2 q)
        (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x.1.2
    have he : HasSum (fun n => ‖x.1.2 n‖^2) (‖x.1.2‖^2) := by
        simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs
    have hfun : (fun n : ℕ => ‖x.1.2 n‖^2) = fun n =>
        formIncrement q n * cylinderVariance q n x.1.1 := by
        funext n
        rw [x.2 n,formCoordinate_sq]
    rw [hfun] at he
    unfold sectorFormEnergy
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (formIncrement_nonneg q n) (cylinderVariance_nonneg q n x.1.1))
        he.summable,he.tsum_eq]

theorem formGraph_domain (f : SectorL2 q) :
    (∃ u : FormCoordinates q, (f,u) ∈ formGraph q) ↔ sectorFormEnergy q f ≠ ∞ := by
    constructor
    · rintro ⟨u,hu⟩
      rw [formGraph_energy q ⟨(f,u),hu⟩]
      exact ENNReal.ofReal_ne_top
    · intro h
      let g (n : ℕ) : ℝ≥0 := ⟨formIncrement q n * cylinderVariance q n f,
        mul_nonneg (formIncrement_nonneg q n) (cylinderVariance_nonneg q n f)⟩
      have he : sectorFormEnergy q f = ∑' n, (g n : ℝ≥0∞) := by
          unfold sectorFormEnergy
          apply tsum_congr
          intro n
          exact ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (formIncrement_nonneg q n) (cylinderVariance_nonneg q n f))
      have hs : Summable (fun n => (g n : ℝ)) :=
          ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (he ▸ h)
      have hm : Memℓp (fun n => formCoordinate q n f) 2 := by
          apply memℓp_gen
          simp only [ENNReal.toReal_ofNat,Real.rpow_two,formCoordinate_sq]
          exact hs
      exact ⟨⟨_,hm⟩,fun n => rfl⟩

theorem formGraph_cylinder (n : ℕ) (f : SectorL2 q) (hf : f ∈ cylinderSpace q n) :
    ∃ u : FormCoordinates q, (f,u) ∈ formGraph q := by
    have hs : Summable (fun m => formIncrement q m * cylinderVariance q m f) := by
        apply summable_of_ne_finset_zero (s := Finset.range n)
        intro m hm
        have hn : n ≤ m := Nat.le_of_not_gt (fun h => hm (Finset.mem_range.mpr h))
        rw [cylinderVariance_cylinder_zero q hn f hf,mul_zero]
    have hm : Memℓp (fun m => formCoordinate q m f) 2 := by
        apply memℓp_gen
        simp only [ENNReal.toReal_ofNat,Real.rpow_two,formCoordinate_sq]
        exact hs
    exact ⟨⟨_,hm⟩,fun m => rfl⟩

theorem formGraph_domain_dense : Dense {f : SectorL2 q | ∃ u : FormCoordinates q, (f,u) ∈ formGraph q} := by
    apply (cylinderL2_dense q).mono
    rintro f ⟨n,g,rfl⟩
    exact formGraph_cylinder q n _ ⟨g,rfl⟩

theorem formGraph_domain_normal_contraction {C : ℝ → ℝ}
    (hC : LipschitzWith 1 C) (h0 : C 0 = 0) {f : SectorL2 q}
    (h : ∃ u : FormCoordinates q, (f,u) ∈ formGraph q) :
    ∃ u : FormCoordinates q, (contractL2 q hC h0 f,u) ∈ formGraph q := by
    apply (formGraph_domain q _).mpr
    exact ne_top_of_le_ne_top ((formGraph_domain q f).mp h)
        (sectorFormEnergy_normal_contraction q hC h0 f)


def formCoordinateProjection (m : ℕ) : FormCoordinates q →L[ℝ] FormCoordinates q :=
    lp.mapCLM 2 (fun _ => cylinderAverage q m) zero_le_one (fun _ => cylinderAverage_contract q m)

theorem formCoordinateProjection_apply (m : ℕ) (u : FormCoordinates q) (n : ℕ) :
    formCoordinateProjection q m u n = cylinderAverage q m (u n) := rfl

theorem formCoordinateProjection_tendsto (u : FormCoordinates q) :
    Tendsto (fun m => formCoordinateProjection q m u) atTop (𝓝 u) := by
    have hsum : Summable (fun n => ‖u n‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
          (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    let e (m n : ℕ) := ‖cylinderAverage q m (u n) - u n‖^2
    have he (n : ℕ) : Tendsto (fun m => e m n) atTop (𝓝 0) := by
        have h := tendsto_iff_norm_sub_tendsto_zero.mp (cylinderAverage_tendsto q (u n))
        simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.pow 2
    have hb (m n : ℕ) : ‖e m n‖ ≤ 4 * ‖u n‖^2 := by
        have ha : ‖cylinderAverage q m (u n)‖ ≤ ‖u n‖ :=
          ((cylinderAverage q m).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (cylinderAverage_contract q m))
        have hd := norm_sub_le (cylinderAverage q m (u n)) (u n)
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have hh : ‖cylinderAverage q m (u n) - u n‖ ≤ 2 * ‖u n‖ := by linarith
        calc
          _ ≤ (2 * ‖u n‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hh _
          _ = _ := by ring
    have ht := tendsto_tsum_of_dominated_convergence (hsum.mul_left 4) he
        (Eventually.of_forall hb)
    rw [tsum_zero] at ht
    have hnorm (m : ℕ) : ‖formCoordinateProjection q m u - u‖^2 = ∑' n, e m n := by
        simpa only [ENNReal.toReal_ofNat,Real.rpow_two,lp.coeFn_sub,Pi.sub_apply,
          formCoordinateProjection_apply,e] using
          lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            (formCoordinateProjection q m u - u)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := (Real.continuous_sqrt.tendsto 0).comp ht
    rw [Real.sqrt_zero] at hh
    refine hh.congr (fun m => ?_)
    change Real.sqrt (∑' n, e m n) = _
    rw [← hnorm,Real.sqrt_sq (norm_nonneg _)]

def formGraphApprox (x : formGraph q) (m : ℕ) : formGraph q :=
    ⟨(cylinderAverage q m x.1.1,formCoordinateProjection q m x.1.2),fun n => by
        change formCoordinateProjection q m x.1.2 n =
          formCoordinate q n (cylinderAverage q m x.1.1)
        rw [formCoordinateProjection_apply,x.2 n]
        change cylinderAverage q m (Real.sqrt (formIncrement q n) • cylinderResidual q n x.1.1) =
            Real.sqrt (formIncrement q n) • cylinderResidual q n (cylinderAverage q m x.1.1)
        rw [map_smul,cylinderResidual_projection_commute]⟩

theorem formGraphApprox_tendsto (x : formGraph q) :
    Tendsto (formGraphApprox q x) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    exact (cylinderAverage_tendsto q x.1.1).prodMk_nhds (formCoordinateProjection_tendsto q x.1.2)

theorem formGraph_cylinder_core :
    Dense {x : formGraph q | ∃ n, x.1.1 ∈ cylinderSpace q n} := by
    intro x
    apply isClosed_closure.mem_of_tendsto (formGraphApprox_tendsto q x)
    exact Eventually.of_forall (fun n => subset_closure (show ∃ k,
        (formGraphApprox q x n).1.1 ∈ cylinderSpace q k from ⟨n,cylinderAverage_mem q n _⟩))

end
end CL36Sector
