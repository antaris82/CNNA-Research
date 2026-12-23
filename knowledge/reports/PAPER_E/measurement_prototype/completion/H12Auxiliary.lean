import DotRenewBackAction

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.DotRenewBackAction
namespace CNNA.PaperECompletion
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "R" => ffDRPPhaseReady
local notation "V" => CNNA.PaperERegeneration.Control.partialCell
local notation "G" => (𝟙+𝟙:F)

variable (p : N) (g : FFLateralSite)

theorem distance_jump :
    E p (D p (R p g) (V p g)) = G ∧
    E p (D p (renew p g G (R p g)) (renew p g G (V p g))) = G+G := by
    obtain ⟨hb,ha⟩ := actual_partial_cross p g
    have hv : E p (V p g) = G := (live_contact p g G _ (ready_live p g)).2
    rw [ff_wd_difference_energy,ff_wd_difference_energy,renew_cost,renew_cost,hb,ha,
        ready_energy,hv,add_zero,neg_zero,add_zero,add_assoc,add_neg_cancel,add_zero]
    exact ⟨rfl,rfl⟩

variable {X : Type} (δ : X → X → F)

def additive_isometry (U : H p × X → H p × X) : Prop :=
    ∀ x y, E p (D p (U x).1 (U y).1) + δ (U x).2 (U y).2 =
        E p (D p x.1 y.1) + δ x.2 y.2

theorem auxiliary_identity (U : H p × X → H p × X)
    (hu : additive_isometry p δ U) (x y : X)
    (hx : (U (R p g,x)).1 = renew p g G (R p g))
    (hy : (U (V p g,y)).1 = renew p g G (V p g)) :
    δ x y = G + δ (U (R p g,x)).2 (U (V p g,y)).2 := by
    have h := hu (R p g,x) (V p g,y)
    dsimp only at h
    obtain ⟨hb,ha⟩ := distance_jump p g
    rw [hx,hy,hb,ha,add_assoc] at h
    have t := congrArg (fun z : F => -G + z) h
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at t
    exact t.symm

theorem auxiliary_minimum (hδ : ∀ x y, 𝟘 ≤ δ x y) (U : H p × X → H p × X)
    (hu : additive_isometry p δ U) (x y : X)
    (hx : (U (R p g,x)).1 = renew p g G (R p g))
    (hy : (U (V p g,y)).1 = renew p g G (V p g)) :
    G ≤ δ x y := by
    rw [auxiliary_identity p g δ U hu x y hx hy]
    have h := TreeR.add_le_add_left G (hδ (U (R p g,x)).2 (U (V p g,y)).2)
    rwa [add_zero] at h

theorem no_common_auxiliary (hδ : ∀ x y, 𝟘 ≤ δ x y) (x : X) (h₀ : δ x x = 𝟘) :
    ¬∃ U : H p × X → H p × X, additive_isometry p δ U ∧
        (U (R p g,x)).1 = renew p g G (R p g) ∧
        (U (V p g,x)).1 = renew p g G (V p g) := by
    rintro ⟨U,hu,hx,hy⟩
    have h := auxiliary_minimum p g δ hδ U hu x x hx hy
    rw [h₀] at h
    have t := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
    rw [zero_add] at t
    exact TreeR.not_lt_of_le h (TreeR.lt_trans TreeR.zero_lt_one t)

end CNNA.PaperECompletion
