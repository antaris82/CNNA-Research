import Unit16ALive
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

open CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap

theorem translation (f : H p → H p) (h : ∀ x y, B p (f x) (f y) = B p x y)
    (w z : H p) (hz : B p z z = B p w w) (hw : ∀ x, B p (f x) z = B p x w)
    (x : H p) (a : F) :
    f (A p x (S p a w)) = A p (f x) (S p a z) := by
  let d := D p (f (A p x (S p a w))) (A p (f x) (S p a z))
  have from_image (y : H p) : B p (f y) d = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right,h,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,h,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,hw,add_neg_cancel]
  have at_z : B p z d = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_difference_left,hw,
      omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,hw,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,hz,add_neg_cancel]
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply (omegaHaarCompletion_pair_definite p d).mp
  rw [omegaHaarCompletion_pair_difference_left,from_image,omegaHaarCompletion_pair_add_left,
    from_image,omegaHaarCompletion_pair_scale_left,at_z,mul_zero,zero_add,zero_add,neg_zero]

def past (i : Bool) (k : TreeN) :=
  X p (if i then r.c.g.first else r.c.g.second) (s k)

def postRoute := recordStep p r.c (fun x => x) (station r true) (station r false)

theorem shift_at (a : C) (i : Bool) (k : TreeN) (x : H p) (v : F) :
    routeStep r a (A p x (S p v (past r i k))) =
      A p (routeStep r a x) (S p v (past r i (s k))) := by
  have ht := native_pair r.hh r173Rotation_one_unit r173Rotation_one_unit
  have hw : r.T (past r i k) = past r i k := by
    apply fixed_dark r.hh
    cases i
    · exact old_left_dark p r.c (s k)
    · exact old_right_dark p r.c (s k)
  have th := translation r.T ht (past r i k) (past r i k) rfl
    (fun y => by rw [← hw, ht, hw]) x v
  have hp : ∀ y, B p (postRoute r y) (past r i (s k)) = B p y (past r i k) := by
    intro y
    unfold postRoute recordStep past
    have m := ff_paired_step_synchronous p r.c.g (s k)
    cases i
    · rw [ite_eq_right (fun h : false = true => nomatch h)]
      rw [← m.2.2.2]
      unfold ffPairedLateralStep
      rw [ff_lateral_limit_pair,ff_lateral_limit_pair,tap_old_left]
    · rw [ite_eq_left rfl]
      rw [← m.2.2.1]
      unfold ffPairedLateralStep
      rw [ff_lateral_limit_pair,ff_lateral_limit_pair,tap_old_right]
  change postRoute r (PaperELive.inject r (A p x (S p v (past r i k))) a) =
    A p (postRoute r (PaperELive.inject r x a)) _
  unfold PaperELive.inject
  rw [th,omegaHaarCompletion_add_assoc,omegaHaarCompletion_add_comm p (S p v (past r i k)),
    ← omegaHaarCompletion_add_assoc]
  exact translation (postRoute r) (recordStep_pair p r.c (fun y => y) _ _ (fun _ _ => rfl))
     _ _ (by rw [past,past,cl104_gVV,cl104_gVV]) hp _ _

end CNNA.PaperEUnit.Arrival
