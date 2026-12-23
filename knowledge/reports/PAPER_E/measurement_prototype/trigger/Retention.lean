import Clicks
import WindowSpan
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 190000
set_option maxRecDepth 1200
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit CNNA.PaperETrain
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap
open CNNA.PaperESpace CNNA.PaperECapture
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne

variable (p : N) (c : Site) (g : FFLateralSite)

def slot : List (H p) → TreeN → H p
  | [],_ => Ready p g
  | v::_,[] => v
  | _::xs,_::a => slot xs a

theorem slot_shift (xs : List (H p)) (a : TreeN) :
    slot p g (shift p g xs) a = Roll p g (slot p g xs a) := by
  induction xs generalizing a with
  | nil => exact (ff_drp_phase_release_round_ready p g).symm
  | cons v xs ih =>
    cases a with
    | nil => rfl
    | cons d a => exact ih a

theorem carried (Y : TreeN → F) (K : F) (t a : TreeN) :
    slot p g (walk p g price K Y (s t + a)) a =
    travel (Roll p g) (output p g price K Y t) a := by
  induction a with
  | nil =>
    rw [show ([] : TreeN) = o from rfl,TreeN.add_zero]
    rfl
  | cons d a ih =>
    cases d
    rw [show (UnitChild.only::a : TreeN) = s a from rfl,TreeN.add_succ]
    rw [show ∀ m : TreeN, walk p g price K Y (s m) = output p g price K Y m :: shift p g (walk p g price K Y m) from fun _ => rfl,
        show ∀ v vs, slot p g (v :: vs) (s a) = slot p g vs a from fun _ _ => rfl,slot_shift,ih]
    rfl

theorem stored_age (a : TreeN) : travel (Roll p g) (Rec p g u) a = Rec p g (s a) := by
  induction a with
  | nil => rfl
  | cons d a ih =>
    cases d
    exact (congrArg (Roll p g) ih).trans (ff_drp_phase_release_round_old p g a)

theorem retained (W : H p → H p) (K : F) (x : H p) (l t a : TreeN) (i : Bool)
    (hl : L (s t+a) l) (hv : atRound p c g W K x l i t = Rec p g u) :
    let y := travel (step p c g W K) (start p g x l) (s t+a)
    slot p g (y.used i) a = Rec p g (s a) ∧ lamp p g (slot p g (y.used i) a) = 𝟙 := by
  have ht := front p c g W K x i (TreeN.le_trans (TreeN.le_add (s t) a) hl)
  have he := ht.symm.trans hv
  obtain ⟨r,hr⟩ := TreeN.exists_of_le hl
  rw [hr,realization]
  dsimp only [built]
  rw [carried,he,stored_age,lamp_record]
  exact ⟨rfl,rfl⟩

theorem equal_control (W : H p → H p) (K : F) (x : H p) (l t : TreeN)
    (hl : L (s t) l) (he : drive p c W x false = drive p c W x true) :
    atRound p c g W K x l false t = atRound p c g W K x l true t := by
  rw [front _ _ _ _ _ _ _ hl,front _ _ _ _ _ _ _ hl,he]

theorem cross_defect (x y : H p) (W : H p → H p) (h : B p (W x) (W y) = B p x y)
    (K a b : F) (ha : K*a ≤ 𝟘) (hb : 𝟙 ≤ K*b) :
    B p (W x) (W y) + B p (contact p g K a (Ready p g)) (contact p g K b (Ready p g)) ≠
    B p x y + B p (Ready p g) (Ready p g) := by
  rw [h,contact_ready _ _ _ _ ha,contact_fire _ _ _ _ hb,ready_record,ready_norm]
  intro hx
  have hh := add_left_cancel hx
  have hp := CNNA.Elastic.sum_pos (TreeR.zero_lt_one (K:=QStar)) TreeR.zero_lt_one
  rw [← hh] at hp
  exact TreeR.lt_irrefl _ hp

end CNNA.PaperEActivation
