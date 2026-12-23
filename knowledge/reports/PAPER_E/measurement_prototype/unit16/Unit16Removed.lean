import Unit16Triple
import Unit16LActual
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

theorem one_state :
    driven p g u = Limits.cell p g Y O.2 := initial_contact p g

theorem one_visit : Y*Y + O.2*O.2 = 𝟙 := by
  have he := Transport.control_angle
  rwa [port_cos,neg_mul,mul_neg,neg_neg] at he

theorem lost_control {p : N} (g : FFLateralSite) {n : TreeN} {f : H p → Bank p n}
    (hf : Limits.Protocol p n f) :
    let v := driven p g u
    let r := R p g
    let h := Limits.cost Y O.2
    𝟘 < h ∧
    (∀ lit rest, Limits.Test lit rest → stored p g (ticks u) ≤ lit (f v) (f v) →
       h*h ≤ lit (f r) (f r)) ∧
    (∃ lit rest, Limits.Test lit rest ∧ lit (f r) (f r) = h*h ∧
       lit (f v) (f v) = stored p g (ticks u)) := by
  dsimp only
  rw [active,one_state p g]
  obtain ⟨_,_,_,ha,_⟩ := Limits.lower_data one_visit retention_pos sine_pos
  exact ⟨ha,fun _ _ hc goal => Limits.leakage g hf one_visit retention_pos sine_pos hc goal,
     Limits.sharp g hf one_visit retention_pos sine_pos⟩

end CNNA.PaperEUnit.Exchange
