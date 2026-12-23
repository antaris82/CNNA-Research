import Unit16Device
import Unit16Trial
import Unit16AOnline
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
open Arrival (pickup index)
variable {p} (r : Setup p) {c : Site} (m : Machine p c) (k : F) (n b d t : TreeN)

local notation "src" => emittedPair m g k r n b
local notation "num" => (TreeR.natR : TreeN → F)
def installed := Arrival.online r g m k (run p r.g t) (s (s d)) (amplify p r.g d) n b
local notation "trial" => installed g r m k n b d t

theorem actual (j : TreeN) :
    let q := src j
    let x := initial p d (packet p r.g q.1 q.2)
    let y := device p r.g d t x
    (trial (pickup r j)).records = y :: (trial (index r j)).records ∧
    Cascade.tally p d y = num (s d) * (q.2*q.2 * stored p r.g t) ∧
    Cascade.tally p d y + Cascade.fuel p r.g d y = Cascade.fuel p r.g d x ∧
    inverse p r.g d t y = x := by
  dsimp only
  refine ⟨?_,?_,(account_device p r.g d t _ _).2.2.1,(unitary_device p r.g d t).back _⟩
  · rw [prepare]
    exact Arrival.online_recorded r g m k (run p r.g t) _ (amplify p r.g d) n b j
  · rw [(account_device p r.g d t _ _).2.1,weight]

theorem sum_rows (i : TreeN) :
    let zs := (trial (Arrival.latency r+i)).records
    Arrival.archiveForm p (s (s d)) zs zs = packetPair src src i :=
  Arrival.online_all_rows r g m k _ _ _ n b (reversible p r.g t) (faithful p r.g d) i

theorem total_budget (hk : ofQ (PaperEPilot.gain n) ≤ k) (i : TreeN) :
    Arrival.onlineInUse b (trial i) =
       𝟙 + num n * (𝟙+𝟙) + (m.charge*m.charge+num n)*r173RotationNorm ideal :=
  Arrival.online_closed r g m k _ _ _ n b (reversible p r.g t) (faithful p r.g d) hk i

end CNNA.PaperEUnit.Exchange
