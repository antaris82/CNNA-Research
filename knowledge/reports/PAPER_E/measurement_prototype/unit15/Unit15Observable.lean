import Unit15Yield
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit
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
variable (p : N) (g : FFLateralSite)

open CNNA.DotActiveDetector
theorem output (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙) (n : TreeN) :
    𝟙 + -outcome p g v a b n = repeatProduct (a*a) n * (𝟙 + -lamp p g v) := by
  have t := congrArg (fun y : F => y + -outcome p g v a b n) (actual_yield p g v hv a b h n)
  rw [add_right_comm,add_neg_cancel,zero_add] at t
  exact t.symm

theorem two_controls (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙) :
    outcome p g v a b TreeN.two = lamp p g (contact p g 𝟙 (b*b) v) := by
  have hl := TreeR.add_le_add_right (b*b) (omegaReal_square_nonneg a)
  rw [zero_add,h] at hl
  have he : response (b*b) = b*b := r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (omegaReal_square_nonneg b) hl
  have hs : reserve (b*b) = a*a := by
    rw [reserve,he,← h,add_assoc,add_neg_cancel,add_zero]
  have hw : yield (b*b) + reserve (b*b)*reserve (b*b) = 𝟙 := fraction_complement (b*b)
  rw [hs] at hw
  have hz := actual_yield p g v hv a b h TreeN.two
  change outcome p g v a b TreeN.two + (a*a*(a*a*𝟙)) * (𝟙 + -lamp p g v) = 𝟙 at hz
  rw [mul_one,mul_comm (a*a*(a*a))] at hz
  rw [contact_balance p g _ _ hv,one_mul]
  apply add_right_cancel (c := (𝟙 + -lamp p g v)*(a*a*(a*a)))
  rw [hz,add_assoc,← left_distrib,hw,mul_one,add_left_comm,add_neg_cancel,add_zero]

theorem cubic (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙)
    (hb : b*b = lamp p g v) :
    outcome p g v a b TreeN.two = lamp p g (renew p g 𝟙 v) := by
  rw [two_controls p g v hv a b h,hb,renew]

theorem partial_unfinished (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙)
    (n : TreeN) (ha : 𝟘 < a*a) (hs : lamp p g v < 𝟙) :
    outcome p g v a b n < 𝟙 := by
  have hi : 𝟘 < repeatProduct (a*a) n := by
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons j n ih => exact TreeR.mul_pos ha ih
  have hp := TreeR.add_lt_add_right (outcome p g v a b n) (TreeR.mul_pos hi (gap_pos hs))
  rwa [zero_add,add_comm _ (outcome p g v a b n),actual_yield p g v hv a b h n] at hp

end CNNA.PaperEUnit
