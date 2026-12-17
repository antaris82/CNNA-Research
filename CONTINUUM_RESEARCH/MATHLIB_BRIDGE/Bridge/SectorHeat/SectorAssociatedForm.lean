import Bridge.SectorHeat.SectorGenerator
import Mathlib.Analysis.InnerProductSpace.l2Space
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorAssociatedForm.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorAssociatedForm.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open MeasureTheory CNNAComparison Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CL36Sector

noncomputable section

variable (q : ℕ) [NeZero q]

def spectralEnergyTerm (f : SectorL2 q) (n : ℕ) : ℝ :=
    boundaryRate (q : ℝ) n * ‖cylinderDetail q n f‖^2

private theorem rate_nonneg (n : ℕ) : 0 ≤ boundaryRate (q : ℝ) n :=
    boundary_rate_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) n

theorem spectralEnergyTerm_nonneg (f : SectorL2 q) (n : ℕ) : 0 ≤ spectralEnergyTerm q f n :=
    mul_nonneg (rate_nonneg q n) (sq_nonneg _)

theorem formGraph_spectral_summable (x : formGraph q) : Summable (spectralEnergyTerm q x.1.1) := by
    have h : (∑' n, ENNReal.ofReal (spectralEnergyTerm q x.1.1 n)) ≠ ∞ := by
      unfold spectralEnergyTerm
      rw [← sectorFormEnergy_spectral q x.1.1,formGraph_energy q x]
      exact ENNReal.ofReal_ne_top
    let a (n : ℕ) : ℝ≥0 := ⟨spectralEnergyTerm q x.1.1 n,spectralEnergyTerm_nonneg q x.1.1 n⟩
    have he (n : ℕ) : ENNReal.ofReal (spectralEnergyTerm q x.1.1 n) = (a n : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (spectralEnergyTerm_nonneg q x.1.1 n)
    simp only [he] at h
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp h

theorem formGraph_spectral_real (x : formGraph q) :
    ‖x.1.2‖^2 = ∑' n, spectralEnergyTerm q x.1.1 n := by
    have he := (formGraph_energy q x).symm.trans (sectorFormEnergy_spectral q x.1.1)
    change ENNReal.ofReal (‖x.1.2‖^2) = ∑' n, ENNReal.ofReal (spectralEnergyTerm q x.1.1 n) at he
    rw [← ENNReal.ofReal_tsum_of_nonneg (spectralEnergyTerm_nonneg q x.1.1)
        (formGraph_spectral_summable q x)] at he
    have hh := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal (tsum_nonneg (spectralEnergyTerm_nonneg q _))] at hh
    exact hh

def sectorFormPair (x y : formGraph q) : ℝ := inner ℝ x.1.2 y.1.2

theorem sectorFormPair_spectral (x y : formGraph q) :
    sectorFormPair q x y = ∑' n, boundaryRate (q : ℝ) n *
        inner ℝ (cylinderDetail q n x.1.1) (cylinderDetail q n y.1.1) := by
    let a := spectralEnergyTerm q x.1.1
    let b := spectralEnergyTerm q y.1.1
    let c := spectralEnergyTerm q (x+y).1.1
    let d (n : ℕ) := boundaryRate (q : ℝ) n *
        inner ℝ (cylinderDetail q n x.1.1) (cylinderDetail q n y.1.1)
    have h (n : ℕ) : c n = a n + b n + 2*d n := by
        change boundaryRate (q : ℝ) n * ‖cylinderDetail q n (x.1.1 + y.1.1)‖^2 = _
        rw [map_add,norm_add_sq_real]
        unfold a b d spectralEnergyTerm
        ring
    have hsum : Summable d := by
        have hsd := (((formGraph_spectral_summable q (x+y)).sub (formGraph_spectral_summable q x)).sub
          (formGraph_spectral_summable q y)).mul_left (1/2 : ℝ)
        refine hsd.congr (fun n => ?_)
        change (1/2 : ℝ)*(c n - a n - b n) = d n
        rw [h]
        ring
    have hEq : (∑' n, c n) = (∑' n, a n) + (∑' n, b n) + 2*∑' n, d n := by
        have hE : c = fun n => (a n + b n) + 2*d n := funext h
        rw [hE,((formGraph_spectral_summable q x).add (formGraph_spectral_summable q y)).tsum_add
            (hsum.mul_left 2), (formGraph_spectral_summable q x).tsum_add
            (formGraph_spectral_summable q y),hsum.tsum_mul_left]
    have h1 := formGraph_spectral_real q x
    have h2 := formGraph_spectral_real q y
    have h3 := formGraph_spectral_real q (x+y)
    change ‖x.1.2 + y.1.2‖^2 = ∑' n, c n at h3
    rw [norm_add_sq_real,hEq] at h3
    change ‖x.1.2‖^2 = ∑' n, a n at h1
    change ‖y.1.2‖^2 = ∑' n, b n at h2
    unfold sectorFormPair
    change _ = ∑' n, d n
    linarith [h1,h2]

theorem generatorGraph_form_domain (hq : 2 ≤ q) {f g : SectorL2 q}
    (hfg : (f,g) ∈ generatorGraph q) : ∃ c : FormCoordinates q, (f,c) ∈ formGraph q := by
    apply (formGraph_domain q f).mpr
    have hs := (generatorGraph_domain q f).mp ⟨g,hfg⟩
    have hv (n : ℕ) : (1 : ℝ) ≤ boundaryRate (q : ℝ) n := by
        have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
        have h := boundary_rate_mono (by linarith : 1 ≤ (q : ℝ)) (Nat.zero_le n)
        have hr : (q : ℝ) - 1 ≤ boundaryRate (q : ℝ) n := by
          have hzero : boundaryRate (q : ℝ) 0 = (q : ℝ) - 1 := by rw [boundaryRate,pow_zero,mul_one]
          rw [hzero] at h
          exact h
        exact (by linarith : (1 : ℝ) ≤ (q : ℝ) - 1).trans hr
    have hs' : Summable (spectralEnergyTerm q f) :=
      Summable.of_nonneg_of_le (spectralEnergyTerm_nonneg q f) (fun n => by
        unfold spectralEnergyTerm
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [hv n]) hs
    rw [sectorFormEnergy_spectral]
    change (∑' n, ENNReal.ofReal (spectralEnergyTerm q f n)) ≠ ∞
    rw [← ENNReal.ofReal_tsum_of_nonneg (spectralEnergyTerm_nonneg q f) hs']
    exact ENNReal.ofReal_ne_top

theorem generatorGraph_associated_pair {x : formGraph q} {g : SectorL2 q}
    (hg : (x.1.1,g) ∈ generatorGraph q) (y : formGraph q) :
    sectorFormPair q x y = inner ℝ g y.1.1 := by
    let a (n : ℕ) := boundaryRate (q : ℝ) n *
        inner ℝ (cylinderDetail q n x.1.1) (cylinderDetail q n y.1.1)
    have hb (m : ℕ) : (∑ n ∈ Finset.range m, a n) =
        inner ℝ g (cylinderAverage q m y.1.1) := by
        rw [cylinderAverage_detail_decomposition q m y.1.1,inner_add_right,inner_sum]
        have h0 : inner ℝ g (cylinderAverage q 0 y.1.1) = 0 := by
            rw [← cylinderAverage_symmetric,hg.1,inner_zero_left]
        rw [h0,zero_add]
        apply Finset.sum_congr rfl
        intro n _
        unfold a
        have hh := cylinderDetail_symmetric q n g (cylinderDetail q n y.1.1)
        rw [cylinderDetail_product,ite_eq_left rfl,hg.2 n,real_inner_smul_left] at hh
        exact hh
    have hs : Summable a := by
        have hsum := (((formGraph_spectral_summable q (x+y)).sub (formGraph_spectral_summable q x)).sub
          (formGraph_spectral_summable q y)).mul_left (1/2 : ℝ)
        refine hsum.congr (fun n => ?_)
        change (1/2 : ℝ)*(spectralEnergyTerm q (x.1.1 + y.1.1) n -
          spectralEnergyTerm q x.1.1 n - spectralEnergyTerm q y.1.1 n) = a n
        unfold spectralEnergyTerm a
        rw [map_add,norm_add_sq_real]
        ring
    have hcont : Continuous fun u : SectorL2 q => inner ℝ g u := continuous_const.inner continuous_id
    have hy := (hcont.tendsto y.1.1).comp (cylinderAverage_tendsto q y.1.1)
    rw [sectorFormPair_spectral]
    exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (hy.congr (fun m => (hb m).symm))

theorem generatorGraph_associated_iff (hq : 2 ≤ q) (x : formGraph q) (g : SectorL2 q) :
    (x.1.1,g) ∈ generatorGraph q ↔ ∀ y : formGraph q, sectorFormPair q x y = inner ℝ g y.1.1 := by
    constructor
    · exact fun h => generatorGraph_associated_pair q h
    · intro h
      apply (generatorGraph_selfAdjointCriterion q x.1.1 g).mpr
      intro y z hyz
      obtain ⟨a,ha⟩ := generatorGraph_form_domain q hq hyz
      let v : formGraph q := ⟨(y,a),ha⟩
      have h' := generatorGraph_associated_pair q (x := v) hyz x
      calc
        _ = inner ℝ z x.1.1 := by rw [real_inner_comm]
        _ = sectorFormPair q v x := h'.symm
        _ = sectorFormPair q x v := by unfold sectorFormPair; rw [real_inner_comm]
        _ = _ := h v

end
end CL36Sector
