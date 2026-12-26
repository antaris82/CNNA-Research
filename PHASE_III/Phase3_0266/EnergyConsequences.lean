import Phase3_0266.EnergyGenerator

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.Rootless.ResponseDynamics LocalStar.CNNA27
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.IntrinsicContact
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.RadiativeEnergy
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "a" => L o
local notation "k" => cl104U p c.g.first c.k
local notation "m" => L (s (s (s o)))
local notation "P" => L (s (s o))
local notation "G" => DonorReload.next p c b
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem response_graph_weights (X : R181ResponseExpr)
    (h : ∀ x, generatorGraph p (responseSkew p X) (G x) = generatorGraph p (responseSkew p X) x) :
    let J := responseSkew p X
    E p (J a) = E p (J k) ∧ E p (J a) = E p (J m) ∧ B p (J a) (J k) = 𝟘 := by
    obtain ⟨h₀,h₁⟩ := skew_weights p c b _ (response_skew p X) h
    exact ⟨h₀,h₁,skew_cross p c b _ (response_skew p X) h⟩

theorem step_not_additive : ¬ Additive p G := by
    intro ha
    obtain ⟨_,x,_,hx⟩ := actual_controls p c
    have hr : plane p c 𝟙 𝟘 = a := r169Frame_first p _ _
    have hk : plane p c 𝟘 𝟙 = k := r169Frame_second p _ _
    have hplus := (affine_pair p c b x (plane p c 𝟙 𝟘)
        (plane_pilot p c 𝟙 𝟘) (plane_slot p c 𝟙 𝟘)).1
    rw [hx,frozen_quarter,neg_zero,hr,hk] at hplus
    have he := ha x a
    rw [hplus,reserve_to_donor] at he
    have hm : post p c b a = m := by
        have h := selected p c b a
        unfold LoadedContact.control at h
        rw [show slot p c.toPorts a = 𝟘 from LoadedContact.slot_orth p c o,mul_zero,frozen_zero,reserve_to_donor] at h
        exact h.symm
    rw [← hm] at he
    have hp : post p c b k = post p c b a := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        have hz := congrArg (B p z) he
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right] at hz
        exact CRing.add_left_cancel hz
    have hh := post_pair p c b a k
    rw [hp,post_pair,LoadedContact.same,(omegaHaarCompletion_pair_comm p a k).trans (Radiative.bank_orth p c o)] at hh
    exact TreeR.zero_ne_one hh.symm

theorem no_common_response : ¬ Common p G := by
    intro h
    exact step_not_additive p c b (common_add p G h)

def weightedPair (w : F) (x y : V p) : F := B p x y + w*(B p P x*B p P y)

theorem weighted_diagonal (w : F) (x : V p) : weightedPair p c w x x = pilotEnergy p c w x := by
    rw [weightedPair,pilotEnergy,omegaHaarCompletion_pair_self]
    rfl

theorem weighted_add (w : F) (x y z : V p) :
    weightedPair p c w (A p x y) z = weightedPair p c w x z + weightedPair p c w y z := by
    unfold weightedPair
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,right_distrib,left_distrib,add_add_add_comm]

theorem weighted_symm (w : F) (x y : V p) :
    weightedPair p c w x y = weightedPair p c w y x := by
    rw [weightedPair,weightedPair,omegaHaarCompletion_pair_comm p x y,mul_comm (B p P x)]

theorem weighted_scale (w r : F) (x y : V p) :
    weightedPair p c w (S p r x) y = r*weightedPair p c w x y := by
    unfold weightedPair
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,mul_assoc,mul_left_comm w r,← left_distrib]

theorem weighted_orthogonal_add (w : F) (x y : V p) (h : B p x y = 𝟘)
    (hp : B p P x*B p P y = 𝟘) :
    pilotEnergy p c w (A p x y) = pilotEnergy p c w x + pilotEnergy p c w y := by
    have hxy : weightedPair p c w x y = 𝟘 := by rw [weightedPair,h,hp,mul_zero,zero_add]
    rw [← weighted_diagonal,weighted_add,weighted_symm p c w x,weighted_symm p c w y,
        weighted_add,weighted_add,hxy,weighted_symm p c w y x,hxy,add_zero,zero_add,
        weighted_diagonal,weighted_diagonal]

end CNNA.RadiativeEnergy
