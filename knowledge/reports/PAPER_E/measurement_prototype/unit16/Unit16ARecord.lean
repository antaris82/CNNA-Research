import Unit16ABalance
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

def lookup : TreeN → List (Bank p u) → Option (Bank p u)
  | [], [] => none
  | [], z::_ => some z
  | _::_, [] => none
  | _::t, _::zs => lookup t zs

def decode (back : Bank p u → Bank p u) (z : Bank p u) : C :=
  takeReady g (re ((Z p,Z p),back z))

variable {c : Site} (m : Machine p c) (k : F) (op : Bank p u → Bank p u)
    (n b : TreeN) {back : Bank p u → Bank p u} (hi : Iso p u op back)
local notation "generated" => emittedPair m g k r n b
local notation "trial" => experiment r g m k op n b

theorem retained (j a : TreeN) :
    let v := generated j
    lookup a (trial (pickup r j+a)).records =
      some (op (supply p (R p r.g) v.1 v.2 u 𝟙)) := by
  induction a with
  | nil =>
    rw [show pickup r j+[] = pickup r j from TreeN.add_zero _,recorded]
    rfl
  | cons i a ih =>
    cases i
    rw [show pickup r j+(UnitChild.only :: a) = s (pickup r j+a) from TreeN.add_succ _ _]
    exact ih

include hi

theorem decode_packet (v : C) :
    decode g back (op (supply p (R p g) v.1 v.2 u 𝟙)) = v := by
  rw [decode,hi.back]
  change (J*B p (R p g) (S p (𝟙*v.1) (R p g)),J*B p (R p g) (S p (𝟙*v.2) (R p g))) = _
  rw [one_mul,one_mul,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    ready_norm,mul_left_comm J v.1,mul_left_comm J v.2,left_distrib,mul_one,c109_half_double,
    mul_one,mul_one]

theorem recovered (j a : TreeN) :
    Option.map (decode r.g back) (lookup a (trial (pickup r j+a)).records) =
      some (generated j) := by
  rw [retained]
  exact congrArg some (decode_packet r.g op hi (generated j))

end CNNA.PaperEUnit.Arrival
