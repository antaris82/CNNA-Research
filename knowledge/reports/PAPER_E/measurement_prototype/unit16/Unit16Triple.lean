import Unit16Response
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

def phi (x : F) := 𝟙 + -((𝟙 + -x)*((𝟙 + -x)*(𝟙 + -x)))
def gain (x : F) := 𝟙 + (x+x*x)

theorem factor (x : F) : phi x = x*gain (𝟙 + -x) := by
  let z := 𝟙 + -x
  have he : x+z=𝟙 := by rw [show z = 𝟙 + -x from rfl,add_comm,add_assoc,neg_add_cancel,add_zero]
  have h : x*gain z + z*(z*z) = 𝟙 := by
    rw [gain,left_distrib,mul_one,left_distrib,add_assoc,add_assoc,← right_distrib,he,one_mul,
        ← right_distrib,he,one_mul,he]
  have e := congrArg (fun t : F => t + -(z*(z*z))) h
  change x*gain z + z*(z*z) + -(z*(z*z)) = phi x at e
  rw [add_assoc,add_neg_cancel,add_zero] at e
  exact e.symm

theorem cube (n : TreeN) :
    residual (ticks n) = residual n*(residual n*residual n) := by
  induction n with
  | nil => change (𝟙 : F)=𝟙*(𝟙*𝟙);rw [one_mul,one_mul]
  | cons i n ih =>
    cases i
    change Y*(Y*(Y*residual (ticks n))) = Y*residual n*(Y*residual n*(Y*residual n))
    rw [ih,mul_mul_mul_comm Y (residual n) Y,mul_mul_mul_comm Y (residual n) (Y*Y),
        mul_assoc Y (Y*Y),mul_assoc Y Y]

theorem compressed (n : TreeN) : stored p g (ticks n) = phi (stored p g n) := by
  have h := ledger p g n
  have e : 𝟙 + -stored p g n = residual n*residual n := by
    rw [← h,add_right_comm,add_neg_cancel,zero_add]
  have k := ledger p g (ticks n)
  rw [cube,mul_mul_mul_comm (residual n)] at k
  rw [phi,e,← k,add_assoc,add_neg_cancel,add_zero]

theorem active (n : TreeN) : stored p g (ticks n) = lamp p g (renew p g 𝟙 (driven p g n)) := by
  rw [compressed,phi,stored,← unit_cube p g (driven_live p g n),neg_add,neg_neg,
      ← add_assoc,add_neg_cancel,zero_add]

theorem increasing {x y : F} (h : x < y) (hx : 𝟘 < x) : gain x < gain y := by
  have hy := TreeR.lt_trans hx h
  have l := TreeR.mul_lt_mul_of_pos_left hx h
  have r := TreeR.mul_lt_mul_of_pos_left hy h
  rw [mul_comm y x] at r
  have k := TreeR.add_lt_add_right x (TreeR.lt_trans l r)
  rw [add_comm _ x,add_comm _ x] at k
  have t := TreeR.add_lt_add_right 𝟙 (TreeR.lt_trans k (TreeR.add_lt_add_right (y*y) h))
  rw [add_comm _ 𝟙,add_comm _ 𝟙] at t
  exact t

theorem shortfall (a b : F) (hb : 𝟘 < b*b) (hs : b*b < 𝟙) (n : TreeN) :
    light p g a b (ticks (s n)) < phi (light p g a b (s n)) := by
  have hi := interior p g 𝟘 𝟙 (by rw [one_mul];exact TreeR.zero_lt_one) n
  rw [weight,one_mul,one_mul] at hi
  have ht := TreeR.mul_lt_mul_of_pos_left hi.1 hs
  rw [mul_one,mul_comm] at ht
  have hk := TreeR.add_lt_add_right (-(b*b*stored p g (s n))) ht
  rw [add_neg_cancel] at hk
  have hd := TreeR.add_lt_add_right (-stored p g (s n)) hi.2
  rw [add_neg_cancel] at hd
  have hf := TreeR.add_lt_add_right (𝟙 + -stored p g (s n)) hk
  rw [zero_add,add_comm _ (𝟙 + _),add_assoc,← add_assoc (-stored p g (s n)),
    neg_add_cancel,zero_add] at hf
  rw [weight,compressed,factor,← mul_assoc,factor,weight]
  exact TreeR.mul_lt_mul_of_pos_left (TreeR.mul_pos hb hi.1) (increasing hf hd)

end CNNA.PaperEUnit.Exchange
