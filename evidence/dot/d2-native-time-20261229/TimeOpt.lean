import AngleRadianCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2Radian CNNA.D2RadianPower CNNA.D2RadianLimit CNNA.D2RadianSymmetry CNNA.D2RadianNorm CNNA.D2RadianCost
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.PaperFNativeSampling LocalStar.SComplex
open CNNA.PaperEWaiting.RealAngle CNNA.SeriesD2Arc CNNA.SeriesD2ArcCost CNNA.SeriesD2Scale

namespace CNNA.D2TimeOpt
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "κ" => (ofQ (inv sixteenQ) : F)

def price (τ h θ : F) : F := κ*(τ*(oct*oct)+h*(θ*θ))

theorem oct_pos : 𝟘 < oct := by
    unfold oct
    simp only [← ofQ_one,← ofQ_add,← ofQ_mul]
    exact ofQ_lt_ofQ (by decide +kernel)

theorem coeff_pos : 𝟘 < κ := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (by decide +kernel)

theorem double_oct_coeff : κ * (oct+oct) = 𝟙 := by
    unfold oct
    simp only [← ofQ_one,← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (TOField.le_antisymm (by decide +kernel) (by decide +kernel))

theorem price_square (τ h θ : F) (hi : h*τ=𝟙) :
        price τ h θ + -θ = (κ*h)*((θ + -(oct*τ))*(θ + -(oct*τ))) := by
    let A := PE.var o
    let X := PE.var (s o)
    let Y := PE.var (s (s o))
    let Z := PE.var (s (s (s o)))
    let K := PE.var (s (s (s (s o))))
    have he := polyCheck_sound (lookup [κ,τ,h,θ,oct]) (show polyCheck
      ((A*Y)*((Z + -(K*X))*(Z + -(K*X))))
      (A*(X*(K*K)+Y*(Z*Z)) + -(A*(K+K)*Z) +
      A*(Y*X + -PE.one)*(K*K*X + -((K+K)*Z)))=true from by decide +kernel)
    change (κ*h)*((θ + -(oct*τ))*(θ + -(oct*τ))) =
      price τ h θ + -(κ*(oct+oct)*θ) +
      κ*(h*τ + -𝟙)*(oct*oct*τ + -((oct+oct)*θ)) at he
    rw [hi,add_neg_cancel,mul_zero,zero_mul,add_zero,double_oct_coeff,one_mul] at he
    exact he.symm

theorem selected_duration (θ : F) (ht : 𝟘<θ) :
    ∃ τ h : F, 𝟘<τ ∧ 𝟘<h ∧ h*τ=𝟙 ∧ oct*τ=θ ∧ price τ h θ=θ := by
    obtain ⟨j,hj⟩ := TreeR.exists_inv_of_apart (Or.inr oct_pos : RApart oct 𝟘)
    have hj0 : 𝟘<j := c109_pos_of_mul_pos oct_pos (by rw [mul_comm j oct,hj]; exact TreeR.zero_lt_one)
    let τ := j*θ
    have hτ : 𝟘<τ := TreeR.mul_pos hj0 ht
    obtain ⟨h,hh⟩ := TreeR.exists_inv_of_apart (Or.inr hτ : RApart τ 𝟘)
    have hh' : h*τ=𝟙 := by rw [mul_comm]; exact hh
    have hh0 : 𝟘<h := c109_pos_of_mul_pos hτ (by rw [hh']; exact TreeR.zero_lt_one)
    have he : oct*τ=θ := by unfold τ; rw [← mul_assoc,hj,one_mul]
    refine ⟨τ,h,hτ,hh0,hh',he,?_⟩
    have hp := price_square τ h θ hh'
    rw [he,add_neg_cancel,mul_zero,mul_zero] at hp
    have hp' := congrArg (fun t : F => t+θ) hp
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at hp'

theorem minimum_bound (τ h θ : F) (hp : 𝟘<τ) (hi : h*τ=𝟙) :
        θ ≤ price τ h θ := by
    have hh0 : 𝟘<h := c109_pos_of_mul_pos hp (by rw [hi]; exact TreeR.zero_lt_one)
    have hs : 𝟘 ≤ (κ*h)*((θ + -(oct*τ))*(θ + -(oct*τ))) :=
        TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.mul_pos coeff_pos hh0)) (c109_mul_self_nonneg _)
        |> (fun h => by rwa [mul_zero] at h)
    rw [← price_square τ h θ hi] at hs
    have hs' := TreeR.add_le_add_right θ hs
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at hs'

theorem minimum_exact (τ h θ : F) (hp : 𝟘<τ) (hi : h*τ=𝟙) :
        price τ h θ = θ ↔ oct*τ=θ := by
    constructor
    · intro he
      have hs := price_square τ h θ hi
      rw [he,add_neg_cancel] at hs
      have hh0 : 𝟘<h := c109_pos_of_mul_pos hp (by rw [hi]; exact TreeR.zero_lt_one)
      have hz := TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr (TreeR.mul_pos coeff_pos hh0) : RApart (κ*h) 𝟘) hs.symm
      have hz' : (θ + -(oct*τ))=𝟘 := by
        apply TreeR.eq_of_not_not_eq
        intro hne
        exact hne (TreeR.eq_zero_of_mul_eq_zero_of_ne hne hz)
      have he' := congrArg (fun t : F => t+oct*τ) hz'
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at he'
      exact he'.symm
    · intro he
      have hs := price_square τ h θ hi
      rw [he,add_neg_cancel,mul_zero,mul_zero] at hs
      have hp' := congrArg (fun t : F => t+θ) hs
      rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at hp'

end CNNA.D2TimeOpt
