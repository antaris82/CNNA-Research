import Unit16Decay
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

theorem limit_light (a b : F) : TreeR.ConvergesTo (light p g a b) (b*b) := by
  have hx := TreeR.converges_mul (omegaRealConverges_constant b) decay
  rw [mul_zero] at hx
  have h := TreeR.converges_add (omegaRealConverges_constant (b*b))
    (TreeR.converges_neg (TreeR.converges_mul hx hx))
  rw [mul_zero,neg_zero,add_zero] at h
  have e : light p g a b = fun n => b*b + -((b*residual n)*(b*residual n)) := by
    funext n
    rw [← debit p g a b n,add_assoc,add_neg_cancel,add_zero]
  rwa [e]

theorem vanish (a b : F) : TreeR.ConvergesTo (overlapSignal p g a b) 𝟘 := by
  have hx := TreeR.converges_mul (omegaRealConverges_constant (a*b)) decay
  rw [mul_zero] at hx
  rw [show overlapSignal p g a b = fun n => a*b*residual n from funext (fun n => (entries p g a b n).2.2)]
  exact hx

theorem interior (a b : F) (hb : 𝟘 < b*b) (n : TreeN) :
    𝟘 < light p g a b (s n) ∧ light p g a b (s n) < b*b := by
  have h : residual (s n) < 𝟙 := TreeR.lt_of_lt_of_le (strict n) (decreases (TreeN.zero_le n))
  have hl := TreeR.mul_lt_mul_of_pos_left (positive (s n)) h
  rw [mul_one] at hl
  have hm := TreeR.add_lt_add_right (-(residual (s n)*residual (s n))) (TreeR.lt_trans hl h)
  rw [add_neg_cancel] at hm
  have he := ledger p g (s n)
  have he' := congrArg (fun z : F => z + -(residual (s n)*residual (s n))) he
  rw [add_assoc,add_neg_cancel,add_zero] at he'
  rw [← he'] at hm
  have hp := TreeR.add_lt_add_right (stored p g (s n)) (TreeR.mul_pos (positive (s n)) (positive (s n)))
  rw [zero_add,add_comm,he] at hp
  have hq := TreeR.mul_lt_mul_of_pos_left hb hp
  rw [mul_one] at hq
  rw [weight]
  exact ⟨TreeR.mul_pos hb hm,hq⟩

theorem restored (a b : F) (n : TreeN) :
    unrun p g n (outputState p g a b n) = packet p g a b := (reversible p g n).back _

end CNNA.PaperEUnit.Exchange
