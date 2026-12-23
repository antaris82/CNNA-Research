import RegrowthCollision
import Phase3_0196.GenesisDRPWordDistance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration
namespace CNNA.DotRenewBackAction

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Q" => PE.one
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "Z" => PE.var (s (s o))

theorem ready_overlap (p : N) (g : FFLateralSite) (a : F) (w : H p) (hw : Stored p g w) :
    B p (Ready p g) (A p (S p a (Ready p g)) w) = (𝟙+𝟙)*a := by
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    ready_norm,stored_orthogonal p g hw,add_zero,mul_comm]

theorem renew_overlap (p : N) (g : FFLateralSite) (κ a : F) (v w : H p)
    (hw : Stored p g w) (hv : v = A p (S p a (Ready p g)) w) :
    B p (renew p g κ (Ready p g)) (renew p g κ v) =
      B p (Ready p g) v + -((𝟙+𝟙)*a*response (κ*lamp p g v)) := by
  let c := lamp p g v
  have hc : Stored p g (contact p g κ c w) := contact_span p g κ c hw False.elim
  have h : B p (Ready p g) (contact p g κ c v) = (𝟙+𝟙)*(a*reserve (κ*c)) := by
    rw [hv,contact_add,contact_scale,contact_form,omegaHaarCompletion_scale_add,
      omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,omegaHaarCompletion_add_assoc]
    exact ready_overlap p g _ _ (.add (.scale _ (.old o)) hc)
  have he := ready_overlap p g a w hw
  rw [← hv] at he
  rw [renew_dark,renew,show lamp p g v = c from rfl,h,he,reserve]
  exact polyCheck_sound (lookup [a,response (κ*c)]) (show polyCheck
    ((Q+Q)*(X*(Q+ -Y))) ((Q+Q)*X+ -((Q+Q)*X*Y)) = true from by decide +kernel)

theorem renew_distance (p : N) (g : FFLateralSite) (κ a : F) (v w : H p)
    (hw : Stored p g w) (hv : v = A p (S p a (Ready p g)) w) :
    E p (D p (renew p g κ (Ready p g)) (renew p g κ v)) =
      E p (D p (Ready p g) v) + ((𝟙+𝟙)*(𝟙+𝟙))*a*response (κ*lamp p g v) := by
  rw [ff_wd_difference_energy,ff_wd_difference_energy,renew_cost,renew_cost,
    renew_overlap p g κ a v w hw hv]
  let C := PE.var (s (s (s o)))
  exact polyCheck_sound (lookup [E p (Ready p g)+E p v,B p (Ready p g) v,a,response (κ*lamp p g v)]) (show polyCheck
    (X+ -((Y+ -((Q+Q)*Z*C))+(Y+ -((Q+Q)*Z*C))))
    ((X+ -(Y+Y))+((Q+Q)*(Q+Q))*Z*C) = true from by decide +kernel)

theorem strict_cross_defect (p : N) (g : FFLateralSite) (κ a : F) (v w : H p)
    (hw : Stored p g w) (hv : v = A p (S p a (Ready p g)) w)
    (ha : 𝟘 < a) (hc : 𝟘 < response (κ*lamp p g v)) :
    ¬ B p (renew p g κ (Ready p g)) (renew p g κ v) = B p (Ready p g) v := by
  rw [renew_overlap p g κ a v w hw hv]
  intro h
  have h' := congrArg (fun z : F => -(B p (Ready p g) v)+z) h
  rw [← add_assoc,neg_add_cancel,zero_add] at h'
  have two : (𝟘:F) < 𝟙+𝟙 := by
    have q := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
    rw [zero_add] at q
    exact TreeR.lt_trans TreeR.zero_lt_one q
  have hp := TreeR.mul_pos (TreeR.mul_pos two ha) hc
  have hz := congrArg (fun z : F => -z) h'
  rw [neg_neg,neg_zero] at hz
  rw [hz] at hp
  exact TreeR.lt_irrefl _ hp

theorem actual_partial_cross (p : N) (g : FFLateralSite) :
    let k : F := 𝟙+𝟙
    let v := CNNA.PaperERegeneration.Control.partialCell p g
    B p (Ready p g) v = 𝟙 ∧
    B p (renew p g k (Ready p g)) (renew p g k v) = 𝟘 := by
  dsimp only
  let k : F := 𝟙+𝟙
  let j := c109Half
  let z := k*(j*j)
  let v := CNNA.PaperERegeneration.Control.partialCell p g
  have hj : 𝟘 < j := c109_half_pos
  have hlt : j < 𝟙 := by
    have q := TreeR.add_lt_add_right j hj
    rwa [zero_add,c109_half_double] at q
  have hz : z = j := by
    unfold z k j
    rw [← mul_assoc,right_distrib,one_mul,c109_half_double,one_mul]
  have hr : response z = j := by
    rw [hz]
    exact r84C_clampR_fixed 𝟙 TOField.zero_le_one j (TreeR.le_of_lt hj) (TreeR.le_of_lt hlt)
  have hL : lamp p g v = j+j*j := (CNNA.PaperERegeneration.Control.second p g).2.2
  have hc : 𝟙 ≤ k*lamp p g v := by
    rw [hL]; unfold k
    rw [left_distrib,right_distrib,right_distrib]
    simp only [one_mul]
    rw [show j+j = 𝟙 from c109_half_double]
    have tt := TreeR.add_le_add (c109_mul_self_nonneg j) (c109_mul_self_nonneg j)
    rw [zero_add] at tt
    exact (by
      have hh := TreeR.add_le_add_left (𝟙:F) tt
      rwa [add_zero] at hh)
  have hv : v = A p (S p (reserve z) (Ready p g)) (S p (amplitude z) (Rec p g (s o))) :=
    contact_form p g k (j*j)
  have hw : Stored p g (S p (amplitude z) (Rec p g (s o))) := .scale _ (.old o)
  have hR : reserve z = j := by
    rw [reserve,hr,← show j+j = 𝟙 from c109_half_double,add_assoc,add_neg_cancel,add_zero]
  have hbefore : B p (Ready p g) v = 𝟙 := by
    rw [hv,ready_overlap p g _ _ hw,hR,right_distrib,one_mul]
    exact c109_half_double
  refine ⟨hbefore,?_⟩
  rw [renew_overlap p g k (reserve z) v _ hw hv,hbefore,hR,response_one hc,mul_one,
    right_distrib,one_mul,show j+j = 𝟙 from c109_half_double,add_neg_cancel]

end CNNA.DotRenewBackAction
