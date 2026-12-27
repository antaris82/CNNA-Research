import Phase3_0271.RegrowthBound
import Phase3_0271.RegrowthCell

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.DotActiveDetector
namespace CNNA.PaperERegeneration
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound

theorem gap_nonneg {z : F} (h : z ≤ 𝟙) : 𝟘 ≤ 𝟙 + -z := by
    have t := TreeR.add_le_add_right (-z) h
    rwa [add_neg_cancel] at t

theorem gap_pos {z : F} (h : z < 𝟙) : 𝟘 < 𝟙 + -z := by
    have t := TreeR.add_lt_add_right (-z) h
    rwa [add_neg_cancel] at t

private theorem commuted (x y : F) : x + (𝟙 + -x)*y = y + (𝟙 + -y)*x := by
    rw [right_distrib,one_mul,neg_mul,right_distrib,one_mul,neg_mul,
        mul_comm x y,add_left_comm]

variable (p : N) (g : FFLateralSite)

theorem renew_mono (κ : F) {v : H p} (h : Live p g v) :
    lamp p g v ≤ lamp p g (renew p g κ v) := by
    rw [renew,contact_balance p g _ _ h]
    have t := TreeR.add_le_add_left (lamp p g v)
        (prod_nonneg (gap_nonneg (lamp_bounds p g h).2) (yield_nonneg (κ * lamp p g v)))
    rwa [add_zero] at t

theorem renew_gap (κ : F) {v : H p} (h : Live p g v) :
    𝟙 + -lamp p g (renew p g κ v) =
    (𝟙 + -lamp p g v) * (reserve (κ * lamp p g v) * reserve (κ * lamp p g v)) := by
    have hc : yield (κ * lamp p g v) +
        reserve (κ * lamp p g v) * reserve (κ * lamp p g v) = 𝟙 := fraction_complement _
    have hd := congrArg (fun z : F => -(yield (κ*lamp p g v)) + z) hc
    rw [← add_assoc,neg_add_cancel,zero_add,add_comm] at hd
    rw [renew,contact_balance p g _ _ h,hd,left_distrib,mul_one,mul_neg,neg_add,add_assoc]

theorem saturated {κ : F} {v : H p} (h : Live p g v) (hg : 𝟙 ≤ κ * lamp p g v) :
    Stored p g (renew p g κ v) ∧ lamp p g (renew p g κ v) = 𝟙 := by
    have hs : Stored p g (renew p g κ v) :=
        contact_span p g _ _ h.1 (fun _ => Or.inr hg)
    exact ⟨hs,stored_lamp p g hs ((renew_cost p g κ v).trans h.2)⟩

theorem renew_grow {κ : F} (hk : 𝟘 ≤ κ) {v : H p} (h : Live p g v)
    (hu : lamp p g (renew p g κ v) < 𝟙) : κ * lamp p g v ≤ lamp p g (renew p g κ v) := by
    have h₀ := (lamp_bounds p g h).1
    have h₁ : κ * lamp p g v ≤ 𝟙 := by
        apply TreeR.le_of_not_lt
        intro hg
        rw [(saturated p g h (TreeR.le_of_lt hg)).2] at hu
        exact TreeR.not_lt_of_le (TreeR.le_refl _) hu
    have e : response (κ * lamp p g v) = κ * lamp p g v :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (prod_nonneg hk h₀) h₁
    have t := TreeR.add_le_add_left (yield (κ * lamp p g v))
        (prod_nonneg (gap_nonneg (yield_le_one (κ * lamp p g v))) h₀)
    rw [add_zero] at t
    rw [renew,contact_balance p g _ _ h,commuted]
    have u := response_le_yield (κ * lamp p g v)
    rw [e] at u
    exact TreeR.le_trans u t

def brightness (κ : F) (v : H p) (n : TreeN) := lamp p g (orbit p g κ v n)

theorem finite_light {κ : F} (hk : 𝟙 < κ) {v : H p} (h : Live p g v)
    (hl : 𝟘 < lamp p g v) (n : TreeN)
    (hn : 𝟙 ≤ TreeR.natR n * ((κ + -𝟙) * lamp p g v)) :
    lamp p g (orbit p g κ v n) = 𝟙 :=
    finite_bound hk (brightness p g κ v) hl
        (fun t => (lamp_bounds p g (live_orbit p g κ h t)).2)
        (fun t => renew_mono p g κ (live_orbit p g κ h t))
        (fun t => renew_grow p g (TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one)
            (TreeR.le_of_lt hk)) (live_orbit p g κ h t)) n hn

theorem finished {κ : F} (hk : 𝟙 < κ) {v : H p} (h : Live p g v)
    (hl : 𝟘 < lamp p g v) :
    ∃ n : TreeN, ∀ m : TreeN,
        Stored p g (orbit p g κ v (n+m)) ∧ lamp p g (orbit p g κ v (n+m)) = 𝟙 ∧
        orbit p g κ v (s (n+m)) = Roll p g (orbit p g κ v (n+m)) ∧
        B p (Rec p g (s o)) (orbit p g κ v (s (n+m))) = 𝟘 := by
    obtain ⟨n,hs⟩ := finite_growth hk (brightness p g κ v) hl
        (fun t => (lamp_bounds p g (live_orbit p g κ h t)).2)
        (fun t => renew_mono p g κ (live_orbit p g κ h t))
        (fun t => renew_grow p g (TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one)
            (TreeR.le_of_lt hk)) (live_orbit p g κ h t))
    refine ⟨s n,fun m => ?_⟩
    rw [TreeN.succ_add]
    have hc : 𝟙 ≤ κ * lamp p g (orbit p g κ v (n+m)) := by
        rw [show lamp p g (orbit p g κ v (n+m)) = 𝟙 from hs m,mul_one]
        exact TreeR.le_of_lt hk
    obtain ⟨ht,hu⟩ := saturated p g (live_orbit p g κ h (n+m)) hc
    exact ⟨ht,hu,renew_stored p g κ ht,stored_no_repeat p g κ _ ht⟩

theorem unit_cube {v : H p} (h : Live p g v) :
    𝟙 + -lamp p g (renew p g 𝟙 v) =
    (𝟙 + -lamp p g v) * ((𝟙 + -lamp p g v) * (𝟙 + -lamp p g v)) := by
    obtain ⟨h₀,h₁⟩ := lamp_bounds p g h
    have e : response (lamp p g v) = lamp p g v :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one _ h₀ h₁
    rw [renew_gap p g _ h,one_mul,reserve,e]

theorem unfinished {κ : F} (hk : 𝟘 ≤ κ) (hk' : κ ≤ 𝟙) {v : H p} (h : Live p g v)
    (hl : lamp p g v < 𝟙) (n : TreeN) : lamp p g (orbit p g κ v n) < 𝟙 := by
    induction n with
    | nil => exact hl
    | cons i n ih =>
        cases i
        let w := orbit p g κ v n
        have hw : Live p g w := live_orbit p g κ h n
        have h₀ := (lamp_bounds p g hw).1
        have t := TreeR.mul_le_mul_of_nonneg_left h₀ hk'
        rw [mul_one,mul_comm] at t
        have h₁ := TreeR.lt_of_le_of_lt t ih
        have e : response (κ * lamp p g w) = κ * lamp p g w :=
            r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (prod_nonneg hk h₀) (TreeR.le_of_lt h₁)
        have u : 𝟘 < reserve (κ * lamp p g w) := by rw [reserve,e]; exact gap_pos h₁
        have a := TreeR.mul_lt_mul_of_pos_left u u
        rw [mul_zero] at a
        have b := TreeR.mul_lt_mul_of_pos_left (gap_pos ih) a
        rw [mul_zero,← renew_gap p g κ hw] at b
        have c := TreeR.add_lt_add_right (lamp p g (renew p g κ w)) b
        rw [zero_add,add_assoc,neg_add_cancel,add_zero] at c
        exact c

end CNNA.PaperERegeneration
