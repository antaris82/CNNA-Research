import Unit15DGram
import ConsolidatedR85.HaarEnergyNorm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
open CNNA.PaperELive
namespace CNNA.PaperEUnit.Detector

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode
local notation "D" => omegaHaarCompletion_difference
local notation "R" => omegaHaarCompletion_reminimize
local notation "J" => c109Half
local notation "T" => (𝟙+𝟙:F)
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Q" => PE.one
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "norm" => r85D_energyNorm
variable {p q z : N}
local notation "doseOf" => CNNA.PaperETrain.dose
def quarter := P * J * J
def amount := (quarter + quarter) + quarter
def probe := r84C_sqrtR (J * amount)
def balance (t : F) := doseOf (t * probe) + doseOf probe

theorem two_quarters : quarter + quarter = P * J := by
  rw [quarter,← left_distrib,c109_half_double,mul_one]

theorem four_quarters : quarter + quarter + (quarter + quarter) = P := by
  rw [two_quarters,← left_distrib,c109_half_double,mul_one]

theorem total : amount + quarter = P := by
  rw [amount,add_assoc (quarter + quarter),four_quarters]

theorem bounded : amount ≤ P := by
  have h := TreeR.add_le_add_left amount
    (TreeR.le_of_lt (TreeR.mul_pos (TreeR.mul_pos price_pos c109_half_pos) c109_half_pos))
  change amount + 𝟘 ≤ amount + quarter at h
  rw [add_zero,total] at h
  exact h

theorem probe_dose : doseOf probe = amount := by
  have hp := TreeR.mul_pos price_pos c109_half_pos
  have hn := TreeR.le_of_lt (TreeR.mul_pos hp c109_half_pos)
  have ha := TreeR.add_le_add (TreeR.le_of_lt hp) (show (𝟘:F) ≤ quarter from hn)
  rw [add_zero,← two_quarters] at ha
  change 𝟘 ≤ amount at ha
  rw [PaperETrain.dose,probe,r84C_sqrtR_square _ (r84C_mul_nonneg (TreeR.le_of_lt c109_half_pos) ha)]
  rw [left_distrib,mul_one,← right_distrib,c109_half_double,one_mul]

theorem no_second : balance 𝟘 = amount := by
  rw [balance,probe_dose,zero_mul,PaperETrain.dose,zero_mul,zero_mul,zero_add]

theorem half_second : balance J = J*J*amount + amount := by
  rw [balance,probe_dose]
  have h : (J*probe)*(J*probe)*T = J*J*amount := by
    rw [mul_mul_mul_comm,mul_assoc (J*J),← probe_dose]
    rfl
  exact congrArg (· + amount) h

theorem half_bound : balance J ≤ P := by
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.mul_pos c109_half_pos c109_half_pos)) bounded
  rw [mul_comm (J*J) P,← mul_assoc P] at h
  rw [half_second,add_comm]
  exact TreeR.le_trans (TreeR.add_le_add_left amount h) (by rw [show P * J * J = quarter from rfl, total]; exact TreeR.le_refl _)

theorem full_second : balance 𝟙 = P + P*J := by
  rw [balance,one_mul,probe_dose,amount,add_add_add_comm,four_quarters,two_quarters]

theorem discharge {x : F} (h : 𝟘 < x) : 𝟘 < DotActiveDetector.fraction x := by
  have h₁ : 𝟘 < response x := by
    rcases TreeR.lt_cotrans (response x) (TreeR.zero_lt_one (K:=QStar)) with hu|hu
    · exact hu
    have hu' : x ≤ 𝟙 := TreeR.le_of_not_lt fun hh => by
      rw [response_one (TreeR.le_of_lt hh)] at hu
      exact TreeR.lt_irrefl _ hu
    have hx : response x = x := r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (TreeR.le_of_lt h) hu'
    rwa [hx]
  have h₂ := TreeR.add_le_add_left (𝟙:F) (PaperERegeneration.gap_nonneg (response_hi x))
  rw [add_zero,← add_assoc] at h₂
  exact TreeR.mul_pos h₁ (TreeR.lt_of_lt_of_le TreeR.zero_lt_one h₂)
end CNNA.PaperEUnit.Detector
