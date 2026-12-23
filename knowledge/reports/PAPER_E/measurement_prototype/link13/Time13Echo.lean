import Time13Beam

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


def distance (i : Bool) := path r.a r.b i
def station (i : Bool) := portAt r.z i (distance r i)

def radarStep (i : Bool) (x : H p) := r.T (mirror r (station r i) x)

theorem isometry (i : Bool) (x y : H p) :
    B p (radarStep r i x) (radarStep r i y) = B p x y := by
  rw [radarStep,radarStep,native_pair r.hh r173Rotation_one_unit r173Rotation_one_unit]
  exact gate_pair p r.c 𝟘 quarter quarter_unit _ x y

def probeAt (i : Bool) (a : F) :=
  travel (radarStep r i) (atom p r.c r.z (rayMode i a))

def fieldAt (i : Bool) (a : F) (t : TreeN) :=
  mirror r (station r i) (probeAt r i a t)

theorem outward (i : Bool) (a : F) {t : TreeN} (ht : L t (distance r i)) :
    Spot r (probeAt r i a t) (portAt r.z i t) i a := by
  induction t with
  | nil =>
    rw [(here r.z i []).mpr rfl]
    exact initial r r.z i a
  | cons h t ih =>
    cases h
    have hl := TreeN.lt_of_succ_le ht
    have hh := ih (TreeN.le_of_lt hl)
    have hne : portAt r.z i t ≠ station r i :=
      fun he => TreeN.lt_irrefl _ (((there r.z i).mp he) ▸ hl)
    have m := advance r (passes r hh hne) u
    rw [address,TreeN.add_one] at m
    exact m

theorem returning (i : Bool) (a : F) (n : TreeN) :
    Spot r (fieldAt r i a (distance r i+n)) (portAt (station r i) (!i) n) (!i) (reversed i a) := by
  induction n with
  | nil =>
    rw [(here (station r i) (!i) []).mpr rfl,show distance r i+[] = distance r i from TreeN.add_zero _]
    exact bounces r (outward r i a (TreeN.le_refl (distance r i)))
  | cons h n ih =>
    cases h
    have m := advance r ih u
    rw [address,TreeN.add_one] at m
    have hne : portAt (station r i) (!i) (s n) ≠ station r i :=
      fun he => nomatch (here (station r i) (!i) _).mp he
    rw [show distance r i + (UnitChild.only :: n) = s (distance r i+n) from TreeN.add_succ _ _]
    exact passes r m hne

def atOrigin (i : Bool) (a : F) (t : TreeN) :=
  side (cell p r.c (fieldAt r i a t) r.z) (!i)

theorem transfer (i : Bool) (a : F) (t : TreeN) :
    atOrigin r i a t = if t=distance r i+distance r i then reversed i a else 𝟘 := by
  rcases TreeN.le_or_lt (distance r i) t with h|h
  · obtain ⟨n,rfl⟩ := TreeN.exists_of_le h
    have he (k : TreeN) : portAt (station r i) (!i) k = r.z ↔ k = distance r i := by
      have hh := undo r.z i (distance r i)
      change portAt (station r i) (!i) (distance r i) = r.z at hh
      exact (show portAt (station r i) (!i) k = r.z ↔
        portAt (station r i) (!i) k = portAt (station r i) (!i) (distance r i) by rw [hh]).trans (there _ _)
    have hr := returning r i a n
    split
    · rename_i h
      rw [(he n).mpr (TreeN.add_left_cancel h)] at hr
      exact hr.1
    · rename_i h
      exact hr.2.1 r.z (fun e => h (congrArg (fun j => distance r i + j) ((he n).mp e.symm)))
  have ht : t ≠ distance r i + distance r i :=
    fun e => TreeN.not_lt_of_le (TreeN.le_add (distance r i) (distance r i)) (e ▸ h)
  rw [show (if t=distance r i+distance r i then reversed i a else 𝟘) = 𝟘 by split <;> first | contradiction | rfl]
  have hne : portAt r.z i t ≠ station r i :=
    fun he => TreeN.lt_irrefl _ (((there r.z i).mp he) ▸ h)
  exact (passes r (outward r i a (TreeN.le_of_lt h)) hne).2.2 _

def Echo (i : Bool) (t : TreeN) := atOrigin r i 𝟙 t ≠ 𝟘

theorem echo_iff (i : Bool) (t : TreeN) :
    Echo r i t ↔ t = path r.a r.b i + path r.a r.b i := by
  have hn : (𝟙 : F) ≠ 𝟘 := by
    intro he
    exact TreeR.lt_irrefl _ (he ▸ (TreeR.zero_lt_one (K:=QStar)))
  rw [Echo,transfer]
  change _ ↔ t = distance r i + distance r i
  split
  · rename_i h
    refine ⟨fun _ => h,fun _ => ?_⟩
    cases i
    · intro he
      have ht := congrArg Neg.neg he
      change -(-(𝟙 : F)) = -𝟘 at ht
      rw [neg_neg,neg_zero] at ht
      exact hn ht
    exact hn
  · rename_i h
    exact ⟨fun e => False.elim (e rfl),fun e => False.elim (h e)⟩

end CNNA.PaperERadar
