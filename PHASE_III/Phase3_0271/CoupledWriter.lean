import Phase3_0271.CoupledTrace
import Phase3_0271.OpticalMeter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap
open CNNA.PaperETrain CNNA.PaperESpace CNNA.PaperEPrototype LocalStar.Rootless.PortBridge

namespace CNNA.PaperECapture

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "S" => ffPairedLateralStep
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "E" => omegaHaarCompletion_energy

/-- Twice the sum of squares in the first t protected slots of the current bank, starting at age a.
    This is a state functional. The factor two reconciles the writer's paired modes below. -/
def bank (i : Bool) (x : H p) : TreeN → TreeN → F
  | _, [] => 𝟘
  | a, _::t => dose (read p c i a x) + bank i x (s a) t

def Captures (q : C) (n : TreeN) (W : H p → H p) (z : TreeZ) (i : Bool) (d : TreeN) :=
  ∀ t a, read p c i a (travel W (launchAt p c q n z) (s t+a)) =
    PacketAge.sample p g (state p q n (s t)) i d

variable {p c} {q : C} {n : TreeN} {T R W : H p → H p}
  {j k z : TreeZ} {i : Bool} {d : TreeN}

theorem capture (hh : Native p c U U T R)
    (h : matchesAt p c q n T z (if i then j else k) i d) :
    Captures p c q n (recordStep p c T j k) z i d := by
  intro t a
  rw [← h (s t)]
  cases i
  · exact (history hh j k (launchAt p c q n z) t a).2
  · exact (history hh j k (launchAt p c q n z) t a).1

theorem bank_value (h : Captures p c q n W z i d) (t a : TreeN) :
    bank p c i (travel W (launchAt p c q n z) (t+a)) a t = integrate p q n i d t := by
  induction t generalizing a with
  | nil => rfl
  | cons u t ih =>
    cases u
    change bank p c i (travel W (launchAt p c q n z) (s t+a)) a (s t) = _
    rw [show s t = (UnitChild.only :: t : TreeN) from rfl,bank,integrate,show (UnitChild.only::t : TreeN) = s t from rfl,h t a,
      TreeN.succ_add,← TreeN.add_succ,ih]

theorem current_bank (h : Captures p c q n W z i d) (t : TreeN) :
    bank p c i (travel W (launchAt p c q n z) t) o t = integrate p q n i d t := by
  have he := bank_value h t o
  rwa [TreeN.add_zero] at he

theorem capture_switch (hh : Native p c U U T R) (q : C) (n m d : TreeN) :
    let r := m+d
    let W := recordStep p c T (Z r) (-Z r)
    Captures p c q n W 𝟘 false r ∧ Captures p c q n W 𝟘 true r ∧
    Captures p c q n W (-Z d) false m ∧ Captures p c q n W (-Z d) true (r+d) := by
  obtain ⟨a,b,u,v⟩ := switch q n hh m d
  exact ⟨capture hh a,capture hh b,capture hh u,capture hh v⟩

end CNNA.PaperECapture
