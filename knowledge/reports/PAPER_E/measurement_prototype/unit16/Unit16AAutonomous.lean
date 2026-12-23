import Unit16AArchive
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

structure Coupling (p : N) where
  driver : TreeN → Coupled p
  paths : LiftBuffer p
  spare : H p
  wire : H p
  records : List (Bank p u)

variable {c : Site} (m : Machine p c) (k : F) (op : Bank p u → Bank p u)

def tick (b : TreeN) (x : Coupling p) : Coupling p :=
  let v := PaperELive.output m g k b x.driver
  let row := liftLaunch r b x.paths
  let y := chain r r.g op (admitField (routeStep r row x.wire))
  ⟨drained m g k b x.driver,liftEncode r b v x.paths,PaperELive.inject r x.spare (remnant v),
   y.1.1,y.2 :: x.records⟩

def initialState (n : TreeN) : Coupling p :=
  ⟨PaperELink.single (PaperELink.idle p) (PaperEPilot.system m g k ideal n o) o,liftBlank p,
   Z p,Z p,[]⟩

def experiment (n b : TreeN) := travel (tick r g m k op b) (initialState g m k n)

def store (f : TreeN → C) : TreeN → List (Bank p u)
  | [] => []
  | _::t => sent r r.g op f t :: store f t

variable (n b : TreeN)
local notation "src" => whole m g k r n b
local notation "generated" => emittedPair m g k r n b
local notation "trial" => experiment r g m k op n b

theorem factored (t : TreeN) :
    trial t = ⟨(src t).driver,(src t).paths,(src t).spare,
      field r r.g op generated t,store r op generated t⟩ := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    cases h
    change tick r g m k op b (trial t) = _
    rw [ih]
    rfl

theorem signed_row (t : TreeN) : liftLaunch r b (trial t).paths = generated t := by
  rw [factored]
  rfl

theorem recorded (j : TreeN) :
    let a := generated j
    (trial (pickup r j)).records =
      op (supply p (R p r.g) a.1 a.2 u 𝟙) :: (trial (index r j)).records := by
  rw [factored,factored]
  dsimp only
  have he := forwarded_live r g op m k n b j
  rw [pick_index] at he ⊢
  exact congrArg (fun z => z :: store r op generated (index r j)) he

def value : List (Bank p u) → F
  | [] => 𝟘
  | z::zs => value zs + J*(form p u z z).1

theorem saved (f : TreeN → C) (t : TreeN) :
    value (store r op f t) = archive r r.g op f f t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a
    rw [store,value,ih]
    rfl

end CNNA.PaperEUnit.Arrival
