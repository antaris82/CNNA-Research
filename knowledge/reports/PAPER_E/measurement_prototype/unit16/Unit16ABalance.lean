import Unit16AAutonomous
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.PaperERadar
namespace CNNA.PaperEUnit.Arrival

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
local notation "J" => c109Half
local notation "X" => ffLateralOut
local notation "readAt" => CNNA.PaperECapture.read
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p) (g : FFLateralSite)

open CNNA.PaperEFront (travel)
open CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger CNNA.PaperELink
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.PaperEPilot CNNA.PaperEActivation
local notation "num" => (TreeR.natR : TreeN → F)

def inUse (b : TreeN) (x : Coupling p) :=
  (sumSlots control x.driver (extra b) + slots x.driver (extra b)) +
  (liftWaiting b x.paths + ((E p x.wire + value x.records) + E p x.spare))

variable {c : Site} (m : Machine p c) (k : F) (op : Bank p u → Bank p u)
    (n b : TreeN) {back : Bank p u → Bank p u} (hi : Iso p u op back)
    (hk : ofQ (PaperEPilot.gain n) ≤ k)
local notation "src" => whole m g k r n b
local notation "generated" => emittedPair m g k r n b
local notation "trial" => experiment r g m k op n b
local notation "funds" => PaperELive.reserve r n b

theorem stream_eq : generated = out p b (PaperELive.raw m g k n b) :=
  funext (fun t => (output_eq m g k r n b t).trans (signed_output m g k r n b t))

include hi

theorem wire_account (t : TreeN) :
    E p (trial t).wire + value (trial t).records = packetPair generated generated t := by
  rw [factored]
  dsimp only
  rw [saved,← omegaHaarCompletion_pair_self]
  exact ledger r r.g op hi _ _ _

theorem all_rows (t : TreeN) :
    value (trial (latency r+t)).records = packetPair generated generated t := by
  rw [factored]
  dsimp only
  rw [saved]
  exact faithful r r.g op hi _ _ _

include hk

theorem drained_at_end :
    (trial (latency r+endAt n b)).wire = Z p := by
  have he := wire_account r g m k op n b hi (latency r+endAt n b)
  rw [all_rows r g m k op n b hi,stream_eq,
      charge_fixed m g k n b hk (TreeN.le_add_left _ _)] at he
  apply (omegaHaarCompletion_pair_definite p _).mp
  rw [omegaHaarCompletion_pair_self]
  exact CRing.add_right_cancel (he.trans (zero_add _).symm)

theorem closed (t : TreeN) :
    inUse b (trial t) =
       𝟙 + num n * (𝟙+𝟙) + (m.charge*m.charge+num n)*r173RotationNorm ideal := by
  have he := total m g k r n b hk t
  have hx : (src t).pair =
      observe r (out p b (PaperELive.raw m g k n b)) funds t := by
    change instruments m g k r n b t = _
    rw [instrument_eq,drive_live]
  rw [account,hx,local_finite,local_finite,field_total m g k r n b hk] at he
  rw [inUse,wire_account r g m k op n b hi,stream_eq,factored]
  exact CRing.add_right_cancel he

end CNNA.PaperEUnit.Arrival
