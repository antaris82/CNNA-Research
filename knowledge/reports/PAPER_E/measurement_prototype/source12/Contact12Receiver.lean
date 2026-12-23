import Contact12Extract
import Herald12Stored
import Sync12Digital
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.PaperEPrototype CNNA.PaperEClock CNNA.PaperEPadding
open CNNA.PaperETrain CNNA.PaperETemporal LocalStar.Rootless.PortBridge
open CNNA.SixArm (Site)
open CNNA.PaperESource (Machine)
open CNNA.PaperESync (prior)
namespace CNNA.PaperETrigger.Live
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

variable (q : C) (b : TreeN → Bool) (n : TreeN)

local notation "Q" => CNNA.PaperEPrototype.ideal
local notation "G" => apparatus
local notation "D0" => ffDRPRecordCoordinates

def size : List C → TreeN
  | [] => o
  | _::xs => s (size xs)

theorem plus (xs ys : List C) : size (xs ++ ys) = size xs + size ys := by
  induction xs with
  | nil => exact (TreeN.zero_add _).symm
  | cons z zs ih =>
    change s (size (zs ++ ys)) = s (size zs) + size ys
    rw [TreeN.succ_add,ih]

theorem length (p : N) (n : TreeN) :
    size (program p Q n) = CNNA.PaperETrain.tick n := by
  induction n with
  | nil => rfl
  | cons j n ih =>
    cases j
    change size (program p Q (s n)) = CNNA.PaperETrain.tick (s n)
    rw [snoc,plus,ih,tick_step]
    change _ + s (s (s (s o))) = _
    rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]

def bench (r : Setup p) (d : TreeN → TreeN) (xs : List C) :=
  let v := ffDRPProtectedRounds p G u (AutonomousWrites.start p G u xs)
  let f := fun t => (D0 p G (v t) true o,D0 p G (v t) false o)
  let w := CNNA.PaperEPadding.clock d (size xs)
  let x := shifted p r.c r.z w (paddedStream d f)
  travel (evolve r) (CNNA.PaperEActivation.start p r.g x (r.a+r.b+w))

theorem identity_run (r : Setup p) (d : TreeN → TreeN) (z : TreeN) :
    bench r d (program p Q z) = runAt r z d := by
  unfold bench
  rw [length]
  rfl

theorem to_receivers (r : Setup p) (d : TreeN → TreeN) :
    let x := actual m g 𝟙 Q b n n
    ∃ h : clean g x n o, bench r d (extract g c x n o h) = runAt r (prior b n) d := by
  obtain ⟨h,hh⟩ := complete m g 𝟙 Q b n unit_gain
  refine ⟨h,?_⟩
  rw [hh,identity_run]

end CNNA.PaperETrigger.Live
