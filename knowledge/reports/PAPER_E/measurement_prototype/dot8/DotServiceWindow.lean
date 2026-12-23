import ServiceRun
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService
namespace CNNA.DotServiceWindow
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)
variable {κ K : F} {Y : TreeN → F} {t u b v : TreeN} {xs ys : List (H p)}

def residual (Y : TreeN → F) (t : TreeN) (xs : List (H p)) := Y t + -(mass p g xs * P)

theorem residual_band (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hw : Window Y)
    (hr : Runs p g κ K Y t u xs) : 𝟘 ≤ residual p g Y t xs ∧ residual p g Y t xs ≤ P := by
    obtain ⟨j,hj,hlo,hhi⟩ := invariant p g hk hg hw hr
    rw [← (exact_mass p g hj).1] at hlo hhi
    unfold residual
    constructor
    · have h := TreeR.add_le_add_right (-(mass p g xs*P)) hlo
      rwa [add_neg_cancel] at h
    · rw [right_distrib,one_mul] at hhi
      have h := TreeR.add_le_add_right (-(mass p g xs*P)) hhi
      rwa [add_right_comm (mass p g xs*P),add_neg_cancel,zero_add] at h

theorem window_residual (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hw : Window Y)
    (ha : Runs p g κ K Y t u xs) (hb : Runs p g κ K Y b v ys) :
    let e := residual p g Y b ys + -residual p g Y t xs
    (-P) ≤ e ∧ e ≤ P := by
    have a := residual_band p g hk hg hw ha
    have b' := residual_band p g hk hg hw hb
    have h₁ := TreeR.add_le_add_right (-residual p g Y t xs) b'.1
    have h₂ := TreeR.add_le_add_right (-P + -residual p g Y t xs) a.2
    rw [zero_add] at h₁
    rw [← add_assoc P (-P),add_neg_cancel,zero_add,← add_assoc (residual p g Y t xs),add_comm (residual p g Y t xs) (-P),add_assoc (-P),add_neg_cancel,add_zero] at h₂
    constructor
    · exact TreeR.le_trans h₂ h₁
    · have h₃ := TreeR.add_le_add_right (-residual p g Y t xs) b'.2
      have h₄ := TreeR.add_le_add_right (P + -residual p g Y t xs) a.1
      rw [zero_add,add_left_comm,add_neg_cancel,add_zero] at h₄
      exact TreeR.le_trans h₃ h₄

theorem window_balance (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hw : Window Y)
    (ha : Runs p g κ K Y t u xs) (hb : Runs p g κ K Y b v ys) :
    let e := (Y b + -Y t) + -((mass p g ys + -mass p g xs)*P)
    (-P) ≤ e ∧ e ≤ P := by
    have h := window_residual p g hk hg hw ha hb
    have e : residual p g Y b ys + -residual p g Y t xs =
        (Y b + -Y t) + -((mass p g ys + -mass p g xs)*P) := by
        unfold residual
        rw [neg_add,neg_neg,right_distrib,neg_mul,neg_add,neg_neg,add_assoc,add_left_comm (-(mass p g ys*P)),← add_assoc]
    change (-P) ≤ _ ∧ _ ≤ P
    rw [← e]
    exact h

end CNNA.DotServiceWindow
