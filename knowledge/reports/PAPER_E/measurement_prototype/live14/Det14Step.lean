import Time13Shift
import Flow14Wire
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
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
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "S" => ffPairedLateralStep
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "Y" => CNNA.PaperEClock.inlet
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode

def routeStep (a : C) :=
  recordStep p r.c (fun x => inject r x a) (station r true) (station r false)

def receive (a : C) : Bench p → Bench p :=
  PaperERegeneration.machine p r.c r.g (routeStep r a) r.κ r.K

def idle (l : TreeN) := PaperEActivation.start p r.g (omegaHaarCompletion_zero p) l

def observe (f : TreeN → C) (l : TreeN) : TreeN → Bench p
  | [] => idle r l
  | _::t => receive r (f t) (observe f l t)

def caught (f : TreeN → C) : TreeN → H p
  | [] => omegaHaarCompletion_zero p
  | _::t => routeStep r (f t) (caught f t)

theorem observe_step (f : TreeN → C) (l t : TreeN) :
    observe r f l (s t) = receive r (f t) (observe r f l t) := rfl

theorem caught_step (f : TreeN → C) (t : TreeN) :
    caught r f (s t) = routeStep r (f t) (caught r f t) := rfl

theorem local_budget (a : C) (z : Bench p) (i : Bool) :
    armEnergy p (receive r a z) i = armEnergy p z i :=
  PaperERegeneration.arm_cost p r.c r.g (routeStep r a) r.κ r.K z i

theorem local_finite (f : TreeN → C) (l t : TreeN) (i : Bool) :
    armEnergy p (observe r f l t) i = num l*(𝟙+𝟙) := by
  induction t with
  | nil =>
    change 𝟘 + reserves p i (supply p r.g l) = _
    rw [zero_add,reserve_cost]
  | cons h t ih =>
    cases h
    exact (local_budget r (f t) _ i).trans ih

def counted (f : TreeN → C) (i : Bool) (t : TreeN) := bankOf p r.c i (caught r f t) o t

theorem actual_receiver (f : TreeN → C) (t a : TreeN) :
    observe r f (t+a) t =
      ⟨caught r f t,fun i => tapeOf p r.g r.κ P r.K (counted r f i) t,supply p r.g a⟩ := by
  induction t generalizing a with
  | nil => rfl
  | cons c t ih =>
    cases c
    change receive r (f t) (observe r f (s t+a) t) = _
    rw [TreeN.succ_add,← TreeN.add_succ,ih]
    simp only [receive,PaperERegeneration.machine,TreeN.succ,depth_tape]
    rfl

end CNNA.PaperELive
