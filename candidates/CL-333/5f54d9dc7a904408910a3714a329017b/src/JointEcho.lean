import Time13Echo

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
namespace CNNA.PaperERadar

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

def jointGate (x : H p) := mirror r (station r true) (mirror r (station r false) x)

def jointStep (x : H p) := r.T (jointGate r x)

def jointProbe (i : Bool) (a : F) := travel (jointStep r) (atom p r.c r.z (rayMode i a))

def jointField (i : Bool) (a : F) (t : TreeN) := jointGate r (jointProbe r i a t)

theorem joint_isometry (x y : H p) : B p (jointStep r x) (jointStep r y) = B p x y := by
  rw [jointStep,jointStep,native_pair r.hh r173Rotation_one_unit r173Rotation_one_unit,jointGate,jointGate,mirror]
  rw [gate_pair p r.c 𝟘 quarter quarter_unit]
  exact gate_pair p r.c 𝟘 quarter quarter_unit _ x y

private theorem opposite_ne (j : TreeZ) (i : Bool) (n m : TreeN) (hm : m ≠ o) :
    portAt j i n ≠ portAt j (!i) m := by
  have nonneg (n m : TreeN) (e : Z n = -Z m) : m = o := by
    have hz : Z (n+m) = 𝟘 := by rw [TreeZ.ofN_add,e,neg_add_cancel]
    exact TreeN.eq_zero_of_add_eq_zero_right (TreeZ.ofN_injective hz)
  intro h
  cases i
  · change j + -Z n = j + Z m at h
    have e := congrArg Neg.neg (CRing.add_left_cancel h)
    rw [neg_neg] at e
    exact hm (nonneg n m e)
  · change j + Z n = j + -Z m at h
    exact hm (nonneg n m (CRing.add_left_cancel h))

theorem joint_pass {x : H p} {j : TreeZ} {i : Bool} {a : F}
    (h : Spot r x j i a) (hf : j ≠ station r false) (ht : j ≠ station r true) :
    Spot r (jointGate r x) j i a := passes r (passes r h hf) ht

theorem joint_bounce {x : H p} {i : Bool} {a : F}
    (h : Spot r x (station r i) i a) (hne : station r i ≠ station r (!i)) :
    Spot r (jointGate r x) (station r i) (!i) (reversed i a) := by
  cases i
  · exact passes r (bounces r h) hne
  · exact bounces r (passes r h hne)

theorem joint_outward (i : Bool) (a : F) (hd : distance r (!i) ≠ o) {t : TreeN} (ht : L t (distance r i)) :
    Spot r (jointProbe r i a t) (portAt r.z i t) i a := by
  induction t with
  | nil =>
    rw [(here r.z i []).mpr rfl]
    exact initial r r.z i a
  | cons h t ih =>
    cases h
    have hl := TreeN.lt_of_succ_le ht
    have hh := ih (TreeN.le_of_lt hl)
    have he : portAt r.z i t ≠ station r i := fun e => TreeN.lt_irrefl _ (((there r.z i).mp e) ▸ hl)
    have ho : portAt r.z i t ≠ station r (!i) := opposite_ne r.z i t _ hd
    have hm : Spot r (jointGate r (jointProbe r i a t)) (portAt r.z i t) i a := by
      cases i
      · exact joint_pass r hh he ho
      · exact joint_pass r hh ho he
    have m := advance r hm u
    rw [address,TreeN.add_one] at m
    exact m

private theorem opposite_station (i : Bool) :
    portAt (station r i) (!i) (distance r i+distance r (!i)) = station r (!i) := by
  change portAt (portAt r.z i (distance r i)) (!i) (distance r i+distance r (!i)) = _
  rw [← address,undo]
  rfl

theorem joint_returning (i : Bool) (a : F) (hd : distance r (!i) ≠ o) {n : TreeN} (hn : lt n (distance r i+distance r (!i))) :
    Spot r (jointField r i a (distance r i+n)) (portAt (station r i) (!i) n) (!i) (reversed i a) := by
  induction n with
  | nil =>
    rw [(here (station r i) (!i) []).mpr rfl,show distance r i+[] = distance r i from TreeN.add_zero _]
    exact joint_bounce r (joint_outward r i a hd (TreeN.le_refl _)) (opposite_ne r.z i _ _ hd)
  | cons h n ih =>
    cases h
    have m := advance r (ih (TreeN.lt_trans (TreeN.lt_succ_self _) hn)) u
    rw [address,TreeN.add_one] at m
    have he : portAt (station r i) (!i) (s n) ≠ station r i := fun e => nomatch (here (station r i) (!i) _).mp e
    have ho : portAt (station r i) (!i) (s n) ≠ station r (!i) := by
      intro e
      rw [← opposite_station r i] at e
      exact TreeN.lt_irrefl _ (((there _ _).mp e) ▸ hn)
    rw [show distance r i + (UnitChild.only :: n) = s (distance r i+n) from TreeN.add_succ _ _]
    cases i
    · exact joint_pass r m he ho
    · exact joint_pass r m ho he

def jointOrigin (i : Bool) (a : F) (t : TreeN) := side (cell p r.c (jointField r i a t) r.z) (!i)

theorem joint_first_return (i : Bool) (a : F) (hd : distance r (!i) ≠ o) {t : TreeN} (ht : L t (distance r i+distance r i)) :
    jointOrigin r i a t = if t=distance r i+distance r i then reversed i a else 𝟘 := by
  rcases TreeN.le_or_lt (distance r i) t with h|h
  · obtain ⟨n,rfl⟩ := TreeN.exists_of_le h
    have hn := TreeN.le_of_add_le_add_left ht
    have he (k : TreeN) : portAt (station r i) (!i) k = r.z ↔ k = distance r i := by
      have hh := undo r.z i (distance r i)
      change portAt (station r i) (!i) (distance r i) = r.z at hh
      exact (show portAt (station r i) (!i) k = r.z ↔ portAt (station r i) (!i) k = portAt (station r i) (!i) (distance r i) by rw [hh]).trans (there _ _)
    have hp : lt (distance r i) (distance r i + distance r (!i)) := by
      cases h : distance r (!i) with
      | nil => exact False.elim (hd h)
      | cons c d => cases c; change lt (distance r i) (distance r i+s d); rw [TreeN.add_succ]; exact TreeN.lt_of_le_of_lt (TreeN.le_add _ _) (TreeN.lt_succ_self _)
    have hr := joint_returning r i a hd (TreeN.lt_of_le_of_lt hn hp)
    split
    · rename_i h
      rw [(he n).mpr (TreeN.add_left_cancel h)] at hr
      exact hr.1
    · rename_i h
      exact hr.2.1 r.z (fun e => h (congrArg (fun j => distance r i + j) ((he n).mp e.symm)))
  have he : portAt r.z i t ≠ station r i := fun e => TreeN.lt_irrefl _ (((there r.z i).mp e) ▸ h)
  have ho : portAt r.z i t ≠ station r (!i) := opposite_ne r.z i _ _ hd
  have hh := joint_outward r i a hd (TreeN.le_of_lt h)
  have hr : Spot r (jointGate r (jointProbe r i a t)) (portAt r.z i t) i a := by
    cases i
    · exact joint_pass r hh he ho
    · exact joint_pass r hh ho he
  have hne : t ≠ distance r i+distance r i := fun e => TreeN.not_lt_of_le (TreeN.le_add (distance r i) (distance r i)) (e ▸ h)
  rw [ite_eq_right hne]
  exact hr.2.2 _

end CNNA.PaperERadar
