import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorMeasure.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorMeasure.
-- No import line was renamed; all other lines are unchanged.

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace CL36Sector

noncomputable section

abbrev Path (q : ℕ) := ℕ → Fin q
abbrev Prefix (q n : ℕ) := Fin n → Fin q

variable (q : ℕ) [NeZero q]

def letterMeasure : Measure (Fin q) := uniformOn Set.univ

instance letterProbability : IsProbabilityMeasure (letterMeasure q) :=
    instIsProbabilityMeasure_uniformOn_univ

def sectorMeasure : Measure (Path q) :=
    Measure.infinitePi (fun _ : ℕ => letterMeasure q)

instance sectorProbability : IsProbabilityMeasure (sectorMeasure q) := by
    unfold sectorMeasure
    infer_instance

def prefixMeasure (n : ℕ) : Measure (Prefix q n) := uniformOn Set.univ

instance prefixProbability (n : ℕ) : IsProbabilityMeasure (prefixMeasure q n) :=
    instIsProbabilityMeasure_uniformOn_univ

def restrictPrefix (n : ℕ) (x : Path q) : Prefix q n := fun i => x i.val

omit [NeZero q] in
theorem measurable_restrictPrefix (n : ℕ) : Measurable (restrictPrefix q n) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)

omit [NeZero q] in
theorem continuous_restrictPrefix (n : ℕ) : Continuous (restrictPrefix q n) :=
    continuous_pi (fun i => continuous_apply i.val)

def prefixCell {n : ℕ} (a : Prefix q n) : Set (Path q) :=
    restrictPrefix q n ⁻¹' {a}

omit [NeZero q] in
theorem measurable_prefixCell {n : ℕ} (a : Prefix q n) :
    MeasurableSet (prefixCell q a) := (measurableSet_singleton a).preimage (measurable_restrictPrefix q n)

private theorem uniform_singleton {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (a : A) :
    uniformOn (Set.univ : Set A) {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ,Measure.count_singleton,one_div]

omit [NeZero q] in
theorem prefix_singleton {n : ℕ} (a : Prefix q n) :
    prefixMeasure q n {a} = ((q : ℝ≥0∞) ^ n)⁻¹ := by
    rw [prefixMeasure,uniform_singleton,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
        Nat.cast_pow]

theorem prefixCell_mass {n : ℕ} (a : Prefix q n) :
    sectorMeasure q (prefixCell q a) = ((q : ℝ≥0∞) ^ n)⁻¹ := by
    classical
    let box (k : ℕ) : Set (Fin q) := if h : k < n then {a ⟨k,h⟩} else Set.univ
    have hc : prefixCell q a = Set.pi (↑(Finset.range n) : Set ℕ) box := by
        ext x
        constructor
        · intro hx k hk
          have hk' : k < n := Finset.mem_range.mp hk
          have h : restrictPrefix q n x = a := hx
          change x k ∈ (if h : k < n then {a ⟨k,h⟩} else Set.univ)
          rw [dite_eq_left hk']
          exact congrFun h ⟨k,hk'⟩
        · intro hx
          change restrictPrefix q n x = a
          funext i
          have h := hx i.val (Finset.mem_range.mpr i.isLt)
          change x i.val ∈ (if h : i.val < n then {a ⟨i.val,h⟩} else Set.univ) at h
          rw [dite_eq_left i.isLt] at h
          exact h
    rw [hc,sectorMeasure]
    have hm (k : ℕ) (hk : k ∈ Finset.range n) : MeasurableSet (box k) := by
        dsimp only [box]
        rw [dite_eq_left (Finset.mem_range.mp hk)]
        exact measurableSet_singleton _
    rw [Measure.infinitePi_pi (fun _ : ℕ => letterMeasure q) hm]
    calc
      _ = ∏ k ∈ Finset.range n, (q : ℝ≥0∞)⁻¹ := by
          apply Finset.prod_congr rfl
          intro k hk
          dsimp only [box]
          rw [dite_eq_left (Finset.mem_range.mp hk),letterMeasure,uniform_singleton,Fintype.card_fin]
      _ = _ := by rw [Finset.prod_const,Finset.card_range,ENNReal.inv_pow]

theorem prefix_measurePreserving (n : ℕ) :
    MeasurePreserving (restrictPrefix q n) (sectorMeasure q) (prefixMeasure q n) where
    measurable := measurable_restrictPrefix q n
    map_eq := by
        apply Measure.ext_of_singleton
        intro a
        rw [Measure.map_apply (measurable_restrictPrefix q n) (measurableSet_singleton a)]
        exact (prefixCell_mass q a).trans (prefix_singleton q a).symm

theorem prefix_integral (n : ℕ) (f : Prefix q n → ℝ) :
    (∫ x, f (restrictPrefix q n x) ∂sectorMeasure q) =
      ((q : ℝ)^n)⁻¹ * ∑ a, f a := by
    have hcont : Continuous f := continuous_of_discreteTopology
    have hint : Integrable f (prefixMeasure q n) := hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace f)
    have hp := prefix_measurePreserving q n
    have hm : AEStronglyMeasurable f ((sectorMeasure q).map (restrictPrefix q n)) := by
        rw [hp.map_eq]
        exact hint.aestronglyMeasurable
    have he := integral_map hp.measurable.aemeasurable hm
    rw [hp.map_eq] at he
    rw [← he,integral_fintype hint,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [measureReal_def,prefix_singleton,ENNReal.toReal_inv,ENNReal.toReal_pow,
        ENNReal.toReal_natCast,smul_eq_mul]

end
end CL36Sector
