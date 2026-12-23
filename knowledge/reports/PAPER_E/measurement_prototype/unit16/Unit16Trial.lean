import Unit16Triple
import Unit16Axis
import Unit16Relay
import Unit16ABalance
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

open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.PaperERadar CNNA.PaperESource
open Arrival (experiment pickup index)
variable {p} (r : Setup p) {c : Site} (m : Machine p c) (k : F) (n b : TreeN)

local notation "src" => emittedPair m g k r n b

def circuit (t : TreeN) := experiment r g m k (run p r.g t) n b
def amplifiedRows (d t i : TreeN) :=
  (circuit g r m k n b t i).records.map (readout p r.g d)

theorem row (t j : TreeN) :
    let q := src j
    let x := outputState p r.g q.1 q.2 t
    let trial := circuit g r m k n b t
    (trial (pickup r j)).records = x :: (trial (index r j)).records ∧
      meter p r.g u x + (q.2*residual t)*(q.2*residual t) = q.2*q.2 ∧
      kernel p o x.1 x.2 = q.1*q.2*residual t := by
  exact ⟨Arrival.recorded r g m k (run p r.g t) n b j,
     debit p r.g _ _ _,(entries p r.g _ _ _).2.2⟩

theorem report (d t j : TreeN) :
    let q := src j
    let x := outputState p r.g q.1 q.2 t
    let y := readout p r.g d x
    let archive := amplifiedRows g r m k n b d t
    archive (pickup r j) = y :: archive (index r j) ∧
      Cascade.markers p d y = TreeR.natR d*(q.2*q.2) ∧
      Cascade.markers p d y + Cascade.reservesTotal p r.g d y =
        Cascade.reservesTotal p r.g d (Cascade.extend p d x) ∧
      kernel p (s d) y y = q.1*q.1 + q.2*q.2 := by
  refine ⟨?_,?_,Cascade.pure_debit p r.g d _,?_⟩
  · rw [amplifiedRows,(row g r m k n b t j).1]
    rfl
  · rw [amplified,(entries p r.g _ _ t).2.1]
  · unfold kernel readout
    rw [(Cascade.reversible p r.g d).inner,(Cascade.linear_extension p d).2.2]
    exact whole p r.g _ _ _

theorem account (t i : TreeN) :
    let trial := circuit g r m k n b t
    E p (trial i).wire + Arrival.value (trial i).records = packetPair src src i :=
  Arrival.wire_account r g m k _ n b (reversible p r.g t) i

end CNNA.PaperEUnit.Exchange
