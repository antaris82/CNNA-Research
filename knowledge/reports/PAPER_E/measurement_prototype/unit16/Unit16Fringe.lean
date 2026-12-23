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

def probe (x : Bank p u) := kernel p o (Transport.pre p u x).2 (Transport.pre p u x).2
def leakage (n : TreeN) := probe p (outputState p g O.1 O.2 n)
def contrast : F := (O.1*O.2)*(O.1*O.2)

theorem port (n : TreeN) :
    (Transport.pre p u (outputState p g O.1 O.2 n)).2 =
      arm p (D p (driven p g n) (R p g)) (O.1*O.2) := by
  rw [branches]
  change Transport.stripe p O.1 (-O.2) o (arm p (driven p g n) O.2) (arm p (R p g) O.1) = _
  apply Prod.ext
  · change r169Frame p (S p O.2 (driven p g n)) (S p O.1 (R p g)) O.1 (-O.2) = S p (O.1*O.2) (D p (driven p g n) (R p g))
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [r169Frame,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_difference_right,left_distrib,mul_assoc,neg_mul,
      ← mul_assoc O.2,mul_comm O.2 O.1,mul_neg]
  · change r169Frame p (Z p) (Z p) O.1 (-O.2) = Z p
    rw [r169Frame,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,
       omegaHaarCompletion_zero_add]

theorem distance (n : TreeN) :
    let v := D p (driven p g n) (R p g)
    J*B p v v = (𝟙 + -residual n) + (𝟙 + -residual n) := by
  dsimp only
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
     omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm _ (driven p g n) (R p g),
     omegaHaarCompletion_pair_self,(driven_live p g n).2,ready_norm,left_distrib,mul_neg,
     left_distrib,left_distrib J (B p _ _),mul_neg,mul_neg,surviving,
     left_distrib,mul_one,c109_half_double,neg_add,neg_neg,add_comm (-residual n)]

theorem fringe (n : TreeN) :
    leakage p g n = contrast * ((𝟙 + -residual n)+(𝟙 + -residual n)) := by
  rw [leakage,probe,port]
  unfold kernel
  rw [arm_form,mul_left_comm,distance]
  rfl

theorem erase (n : TreeN) :
    probe p (unrun p g n (outputState p g O.1 O.2 n)) = 𝟘 := by
  rw [restored]
  change leakage p g o = _
  rw [fringe,show residual o = 𝟙 from rfl,add_neg_cancel,add_zero,mul_zero]

end CNNA.PaperEUnit.Exchange
