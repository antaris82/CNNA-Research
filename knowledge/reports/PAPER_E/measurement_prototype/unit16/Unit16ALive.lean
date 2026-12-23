import Unit16AArrive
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

variable {c : Site} (m : CNNA.PaperESource.Machine p c) (k : F) (n b : TreeN)

theorem live_wire (j : TreeN) (hs : TreeN.PathLE (pickup r j) (PaperELive.reserve r n b)) :
    (instruments m g k r n b (pickup r j)).wire = caught r (emittedPair m g k r n b) (pickup r j) := by
  have he : emittedPair m g k r n b = out p b (PaperELive.raw m g k n b) :=
    funext (fun t => (output_eq m g k r n b t).trans (signed_output m g k r n b t))
  obtain ⟨a,ha⟩ := TreeN.exists_of_le hs
  rw [instrument_eq,drive_live,he,ha,actual_receiver]

theorem live_operated (op : Bank p u → Bank p u) (j : TreeN)
    (hs : TreeN.PathLE (pickup r j) (PaperELive.reserve r n b)) :
    let x := (instruments m g k r n b (pickup r j)).wire
    let q := emittedPair m g k r n b j
    chain r r.g op (admitField x) =
      ((withdraw r x,Z p),op (supply p (R p r.g) q.1 q.2 u 𝟙)) := by
  dsimp only
  rw [live_wire r g m k n b j hs,operated]

end CNNA.PaperEUnit.Arrival
