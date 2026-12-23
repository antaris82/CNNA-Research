import Time13Input

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
namespace CNNA.PaperELive

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)

def inject (x : H p) (a : C) : H p :=
    omegaHaarCompletion_add p (r.T x) (atom p r.c r.z a)

def beam (f : TreeN → C) : TreeN → H p
  | [] => omegaHaarCompletion_zero p
  | _::t => inject r (beam f t) (f t)

def arrival (x : H p) (i : Bool) : F :=
    side (cell p r.c x (station r i)) i

theorem beam_zero (f : TreeN → C) : beam r f o = omegaHaarCompletion_zero p := rfl
theorem beam_step (f : TreeN → C) (t : TreeN) :
    beam r f (s t) = inject r (beam r f t) (f t) := rfl

end CNNA.PaperELive
