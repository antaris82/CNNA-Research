import Phase3_0270.NativeEuler

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.NativeEuler CNNA.FiniteGain

namespace CNNA.SeriesD2Window

local notation "F" => TreeR QStar
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival

def loss (b : TreeN) : F := 𝟙 + -R b

theorem finite_error (b n : TreeN) (x y e : F)
        (hx : 𝟘 ≤ x) (hy : ExpNeg x y) (he : 𝟘 ≤ e)
        (h₁ : NativeEuler.count n * loss b ≤ x + e)
        (h₂ : x ≤ NativeEuler.count n * loss b + e) :
        P (R b) n ≤ y + e ∧
        y ≤ P (R b) n + NativeEuler.count n * (loss b * loss b) + e := by
    have hr := native_outlet_survival_interval b
    have h₀ : 𝟘 ≤ loss b := c109_sub_nonneg_of_le (TreeR.le_of_lt hr.2)
    have h₃ : loss b ≤ 𝟙 := by
        have h := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg (TreeR.le_of_lt hr.1))
        rw [neg_zero,add_zero] at h
        exact h
    have h := NativeEuler.estimate x y hx hy (loss b) e n h₀ h₃ he h₁ h₂
    have h₄ : 𝟙 + -loss b = R b := by
        unfold loss
        rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    rw [h₄] at h
    exact h

theorem simultaneous (n : TreeN → TreeN) (τ : F)
        (hn : ConvergesTo (fun b => EarlyInlet.scaledTime b (n b)) τ) :
        ∃ y, ExpNeg (ofQ sixteenQ * τ) y ∧
            ConvergesTo (fun b => P (R b) (n b)) y ∧
            ConvergesTo (fun b => gain b (n b)) (𝟙 + -y) ∧
            ∀ z, ExpNeg (ofQ sixteenQ * τ) z → z = y := by
    obtain ⟨y,hy,hg⟩ := NativeEuler.scaled_exists n τ hn
    exact ⟨y,hy,NativeEuler.scaled_survival n τ y hn hy,hg,
        fun _ hz => NativeEuler.exp_unique hz hy⟩

end CNNA.SeriesD2Window
