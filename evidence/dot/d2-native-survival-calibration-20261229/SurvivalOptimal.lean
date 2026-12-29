import SurvivalCalibration
import TimeSelection

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativeEuler CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.SurvivalCalibration CNNA.SeriesD2Scale CNNA.D2TimeOpt CNNA.D2TimeSelection
namespace CNNA.SurvivalOptimal
local notation "F" => TreeR QStar
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival
local notation "T" => CNNA.EarlyInlet.scaledTime
local notation "K" => (ofQ sixteenQ : F)

theorem matching_survival_iff_duration (n : TreeN → TreeN) (τ u θ : F) (hθ : 𝟘≤θ)
    (ht : ConvergesTo (fun b => T b (n b)) τ)
    (hu : ConvergesTo (fun b => P (R b) (n b)) u) :
    ExpNeg (θ+θ) u ↔ oct*τ=θ := by
    obtain ⟨hτ,he,_,_⟩ := actual_survival_exponent n τ u ht hu
    constructor
    · intro h
      have hi := exp_injective _ _ _ (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hτ)
        (c109_add_nonneg hθ hθ) he h
      have hh : (𝟙+𝟙 : F)*(oct*τ) = (𝟙+𝟙)*θ := by
        simp only [right_distrib,one_mul]
        rw [sixteen_double_oct,right_distrib] at hi
        exact hi
      have hp : (𝟘:F)<𝟙+𝟙 := by
        rw [← ofQ_zero,← ofQ_one,← ofQ_add]
        exact ofQ_lt_ofQ c109_two_pos
      exact TreeR.mul_left_cancel_of_apart (Or.inr hp : RApart (𝟙+𝟙 : F) 𝟘) hh
    · intro h
      rw [sixteen_double_oct,right_distrib,h] at he
      exact he

theorem matching_survival_iff_minimum (n : TreeN → TreeN) (τ h u θ : F) (hθ : 𝟘≤θ)
    (hτ : 𝟘<τ) (hi : h*τ=𝟙)
    (ht : ConvergesTo (fun b => T b (n b)) τ)
    (hu : ConvergesTo (fun b => P (R b) (n b)) u) :
    ExpNeg (θ+θ) u ↔ price τ h θ=θ :=
    (matching_survival_iff_duration n τ u θ hθ ht hu).trans (minimum_exact τ h θ hτ hi).symm

end CNNA.SurvivalOptimal
