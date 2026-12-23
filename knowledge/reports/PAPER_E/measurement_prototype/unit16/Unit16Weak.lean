import Unit15TRotatePower
import Unit15Fuel
import WindowBinary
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

def couple (x : Bank p u) : Bank p u := (wire p g 𝟙 𝟘 x.1, wire p g 𝟙 W x.2)
def uncouple (x : Bank p u) : Bank p u := (unwire p g 𝟙 𝟘 x.1, unwire p g 𝟙 W x.2)

theorem one : Iso p u (couple p g) (uncouple p g) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_,fun z x => ?_,fun x y => ?_⟩
  · exact Prod.ext (wire_inverse p g 𝟙 𝟘 x.1).1 (wire_inverse p g 𝟙 W x.2).1
  · exact Prod.ext (wire_inverse p g 𝟙 𝟘 x.1).2 (wire_inverse p g 𝟙 W x.2).2
  · exact Prod.ext (wire_add p g 𝟙 𝟘 x.1 y.1) (wire_add p g 𝟙 W x.2 y.2)
  · exact Prod.ext (wire_scalar p g 𝟙 𝟘 z x.1) (wire_scalar p g 𝟙 W z x.2)
  · have h := congr (congrArg join (wire_pair p g 𝟙 𝟘 x.1 y.1)) (wire_pair p g 𝟙 W x.2 y.2)
    exact h

def run (n : TreeN) := UnaryPath.iterate (couple p g) n
def unrun (n : TreeN) := UnaryPath.iterate (uncouple p g) n

theorem reversible (n : TreeN) : Iso p u (run p g n) (unrun p g n) := by
  induction n with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons h n ih =>
    have e := Transport.cascade_iso (one p g) ih
    have hu : unrun p g n ∘ uncouple p g = unrun p g (h::n) :=
      funext (Transport.Orbit.commute_iterate (uncouple p g) n)
    rw [hu] at e
    exact e

def packet (a b : F) := supply p (R p g) a b u 𝟙
def driven (n : TreeN) := UnaryPath.iterate (contact p g 𝟙 W) n (R p g)
def outputState (a b : F) (n : TreeN) := run p g n (packet p g a b)

theorem packet_form (a b : F) : packet p g a b = (arm p (R p g) a,arm p (R p g) b) := by
  change (arm p _ (𝟙*a),arm p _ (𝟙*b)) = _
  rw [one_mul,one_mul]

theorem driven_live (n : TreeN) : Live p g (driven p g n) := by
  induction n with
  | nil => exact ready_live p g
  | cons i n ih => exact live_contact p g 𝟙 W ih

theorem branches (a b : F) (n : TreeN) :
    outputState p g a b n = (arm p (R p g) a,arm p (driven p g n) b) := by
  induction n with
  | nil => exact packet_form p g a b
  | cons i n ih =>
    change couple p g (outputState p g a b n) = _
    rw [ih]
    dsimp only [couple]
    rw [wire_arm,wire_arm,contact_ready p g 𝟙 𝟘 (by rw [mul_zero]; exact TreeR.le_refl _)]
    rfl

end CNNA.PaperEUnit.Exchange
