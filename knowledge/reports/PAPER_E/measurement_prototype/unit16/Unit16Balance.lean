import Unit16Trail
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

def light (a b : F) (n : TreeN) := meter p g u (outputState p g a b n)
def overlapSignal (a b : F) (n : TreeN) :=
  kernel p o (outputState p g a b n).1 (outputState p g a b n).2

theorem weight (a b : F) (n : TreeN) : light p g a b n = b*b*stored p g n := by
  rw [light,branches]
  change meter p g o (arm p _ a) + meter p g o (arm p _ b) = _
  rw [arm_meter,arm_meter,lamp_ready,mul_zero,zero_add]
  rfl

theorem debit (a b : F) (n : TreeN) :
    light p g a b n + (b*residual n)*(b*residual n) = b*b := by
  rw [weight,mul_mul_mul_comm b (residual n),← left_distrib,ledger,mul_one]

theorem whole (a b : F) (n : TreeN) :
    let y := outputState p g a b n
    kernel p u y y = a*a + b*b := by
  dsimp only [outputState,kernel]
  rw [(reversible p g n).inner,packet_form]
  change J*((form p o (arm p _ a) (arm p _ a)).1 + (form p o (arm p _ b) (arm p _ b)).1) = _
  rw [arm_form,arm_form,ready_norm,← right_distrib,mul_left_comm,left_distrib J,mul_one,c109_half_double,mul_one]

theorem entries (a b : F) (n : TreeN) :
    let y := outputState p g a b n
    kernel p o y.1 y.1 = a*a ∧ kernel p o y.2 y.2 = b*b ∧
    overlapSignal p g a b n = a*b*residual n := by
  dsimp only [overlapSignal]
  rw [branches]
  dsimp only [Prod.fst,Prod.snd,kernel]
  rw [arm_form,arm_form,arm_form,ready_norm,omegaHaarCompletion_pair_self,(driven_live p g n).2,
     mul_left_comm J (a*b),surviving,mul_left_comm J (a*a),left_distrib J,mul_one,c109_half_double,mul_one,
     mul_left_comm J (b*b),left_distrib J,mul_one,c109_half_double,mul_one]
  exact ⟨rfl,rfl,rfl⟩

theorem trade (a b : F) (n : TreeN) :
    overlapSignal p g a b n * overlapSignal p g a b n + a*a*light p g a b n = a*a*(b*b) := by
  rw [(entries p g a b n).2.2,mul_assoc a, mul_mul_mul_comm a (b*residual n),← left_distrib,add_comm
    ((b*residual n)*(b*residual n)),debit]

theorem determinant (a b : F) (n : TreeN) :
    let y := outputState p g a b n
    kernel p o y.1 y.1 * kernel p o y.2 y.2 + -(overlapSignal p g a b n * overlapSignal p g a b n)
      = a*a*light p g a b n := by
  have he := entries p g a b n
  dsimp only at he ⊢
  rw [he.1,he.2.1,← trade p g a b n,add_right_comm,add_neg_cancel,zero_add]

theorem indicator (a b : F) (n : TreeN) :
    let y := outputState p g a b n
    meter p g o y.1 = 𝟘 ∧ meter p g o y.2 = light p g a b n := by
  dsimp only
  rw [branches,arm_meter,arm_meter,lamp_ready,mul_zero,weight]
  exact ⟨rfl,rfl⟩

end CNNA.PaperEUnit.Exchange
