import Unit16Triple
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

theorem distinguish :
    let w := renew p g 𝟙 (driven p g u)
    let v := driven p g (ticks u)
    lamp p g v = lamp p g w ∧
    J * B p (Q p g (s u)) v < J * B p (Q p g (s u)) w := by
  refine ⟨active p g u,?_⟩
  have he : J*B p (Q p g (s u)) (renew p g 𝟙 (driven p g u)) = O.2 := by
    rw [renew,show u = s o from rfl,← contact_old p g 𝟙 (lamp p g (driven p g (s o))) o,contact_pair]
    exact (newest p g o).trans (one_mul _)
  rw [he]
  have hk := TreeR.mul_lt_mul_of_pos_left sine_pos (strict o)
  rw [show residual o = 𝟙 from rfl,mul_one,mul_comm] at hk
  have h : J * B p (Q p g (s u)) (driven p g (ticks u)) = residual (s o) * O.2 := at_age p g u u
  rwa [h]

end CNNA.PaperEUnit.Exchange
