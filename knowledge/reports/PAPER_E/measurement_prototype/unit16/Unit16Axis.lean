import Unit16Angle
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.DotActiveDetector CNNA.PaperFNativeBinary CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperEUnit.Exchange
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "O" => ffFoilAdjacentCoord o
local notation "W" => ofQ quarterQ
local notation "Y" => ofQ threeQuarterQ
variable (p : N) (g : FFLateralSite)

local notation "Ar" => ffDRPPhaseArmed
local notation "Root" => r84C_sqrtR

theorem armed :
    gate p g 𝟙 W (Ar p g) = r169Frame p (R p g) (Ar p g) O.2 O.1 := by
  let z := (𝟙+𝟙) + -response W
  have hw : B p (normal p g W) (Ar p g) = -(Root z * (𝟙+𝟙)) := by
    rw [normal,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm _ (R p g),
      (ff_drp_phase_release_gram p g).2.2.2.1,(ff_drp_phase_release_gram p g).1,mul_zero,zero_add]
  have hj : J*(Root z*(𝟙+𝟙)) = Root z := by
    rw [mul_left_comm,left_distrib,mul_one,c109_half_double,mul_one]
  rw [gate,one_mul,ffOutletRankReflection,hw,mul_neg,hj,normal,r169Frame,← sine_eq,port_cos,← reserve_eq]
  apply omegaHaarCompletion_pair_ext p
  intro t
  have he : z = 𝟙 + reserve W := add_assoc _ _ _
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
     omegaHaarCompletion_pair_add_right]
  rw [neg_mul,neg_neg,left_distrib,mul_neg,← mul_assoc,← mul_assoc (Root z),
      r84C_sqrtR_square z (second_nonneg W),he,right_distrib,one_mul,
      neg_add,add_comm (B p t (Ar p g)),add_assoc,add_right_comm (-(B p t (Ar p g))),
      neg_add_cancel,zero_add,neg_mul,amplitude,← he,mul_comm (Root z)]

theorem gate_turn (a b : F) :
    gate p g 𝟙 W (r169Frame p (R p g) (Ar p g) a b) =
      r169Frame p (R p g) (Ar p g) (-(turn a (-b)).1) (-(turn a (-b)).2) := by
  have e := gate_form p g 𝟙 W
  rw [one_mul,reserve_eq,sine_eq] at e
  have f := armed p g
  unfold gate at e f ⊢
  rw [r169Frame,ff_outlet_rank_add,ff_outlet_rank_scale,ff_outlet_rank_scale,e,f]
  apply omegaHaarCompletion_pair_ext p
  intro t
  simp only [r169Frame,turn,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  simp only [port_cos,neg_mul,mul_neg,neg_add,neg_neg,left_distrib,right_distrib]
  rw [add_add_add_comm,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
      mul_comm a Y,mul_comm a O.2,mul_comm b O.2,mul_comm b Y,add_comm (O.2*a*_)]

end CNNA.PaperEUnit.Exchange
