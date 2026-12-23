import DotSameInstrumentMix

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
open CNNA.PaperETracking CNNA.DotSameInstrumentMix
namespace CNNA.PaperEAncillary

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "Y" => CNNA.PaperEActivation.drive
local notation "num" => (TreeR.natR : TreeN → F)

variable {p : N} {c : Site} {W T R : H p → H p}
  {q : C} {n a b : TreeN} {z j k : TreeZ} {i : Bool} (g : FFLateralSite) {K : F}
local notation "J" => c109Half

private theorem initial_read (p : N) (c : Site) (q : C) (n : TreeN) (z : TreeZ)
    (i : Bool) (a : TreeN) :
    read p c i a (launchAt p c q n z) = 𝟘 := by
  let w := ffLateralOut p (if i then c.g.first else c.g.second) (s a)
  have hd (b : TreeZ) : cell p c w b = czero := by
    cases i
    · exact old_left_dark p c (s a) b
    · exact old_right_dark p c (s a) b
  have he (f : Profile) (l : List TreeZ) : pairing f (cell p c w) l = 𝟘 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [pairing,hd,ih]
      simp only [czero,mul_zero,add_zero]
  unfold CNNA.PaperECapture.read launchAt shifted
  rw [inject_test]
  exact he _ _

private theorem past_read (hh : Native p c U U T R) (j k : TreeZ) (q : C)
    (n : TreeN) (z : TreeZ) (i : Bool) (t a : TreeN) :
    read p c i (t+a) (travel (recordStep p c T j k) (launchAt p c q n z) t) = 𝟘 := by
  induction t with
  | nil => exact initial_read p c q n z i a
  | cons d t ih =>
    cases d
    change read p c i (s t+a) ((recordStep p c T j k) (travel (recordStep p c T j k) (launchAt p c q n z) t)) = 𝟘
    rw [TreeN.succ_add]
    have h := recordStep_retained hh (native_pair hh r173Rotation_one_unit r173Rotation_one_unit)
      j k (travel (recordStep p c T j k) (launchAt p c q n z) t) (t+a)
    cases i
    · exact h.2.trans ih
    · exact h.1.trans ih

private theorem bank_split (p : N) (c : Site) (x : H p) (i : Bool) (a t d : TreeN) :
    bank p c i x a (t+d) = bank p c i x a t + bank p c i x (a+t) d := by
  induction t generalizing a with
  | nil => rw [show ([] : TreeN) = o from rfl, TreeN.add_zero]; exact (zero_add _).symm
  | cons u t ih =>
    cases u
    change bank p c i x a (s t+d) = bank p c i x a (s t) + bank p c i x (a+s t) d
    rw [TreeN.succ_add,TreeN.add_succ,← TreeN.succ_add]
    change dose _ + bank p c i x (s a) (t+d) = dose _ + bank p c i x (s a) t + _
    rw [ih,add_assoc,TreeN.succ_add]

theorem padded_bank (hh : Native p c U U T R) (j k : TreeZ) (q : C)
    (n : TreeN) (z : TreeZ) (i : Bool) (t d : TreeN) :
    bank p c i (travel (recordStep p c T j k) (launchAt p c q n z) t) o (t+d) =
      Y p c (recordStep p c T j k) (launchAt p c q n z) i t := by
  have he (a : TreeN) :
      bank p c i (travel (recordStep p c T j k) (launchAt p c q n z) t) (t+a) d = 𝟘 := by
    induction d generalizing a with
    | nil => rfl
    | cons b d ih =>
      rw [CNNA.PaperECapture.bank,past_read hh,← TreeN.add_succ,ih,dose,zero_mul,zero_mul,zero_add]
  rw [bank_split,TreeN.zero_add,show bank p c i (travel (recordStep p c T j k) (launchAt p c q n z) t) t d = 𝟘 from
    (by simpa only [TreeN.add_zero] using he o),add_zero]
  rfl

end CNNA.PaperEAncillary
