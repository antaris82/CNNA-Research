import Long11Tail

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
open CNNA.PaperELimit CNNA.PaperFOutletLimit
namespace CNNA.PaperELag.Long

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "p" => D u
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 450000
set_option maxRecDepth 2400

def shape (x y z : F) : F := x + -y + z

structure Zones (a b c d : F) : Prop where
  dc : d < c
  cb : c < b
  ba : d+b < a
  top : a < 𝟙
  pos : 𝟘 < d

variable {x y d a b c r X Y Z U V W : F}

theorem Zones.ca (z : Zones a b c d) : c < a :=
  TreeR.lt_trans z.cb (TreeR.lt_trans (by rw [add_comm];exact above z.pos) z.ba)

theorem Zones.bp (z : Zones a b c d) : 𝟘 < b :=
  TreeR.lt_trans z.pos (TreeR.lt_trans z.dc z.cb)

theorem Zones.ba' (z : Zones a b c d) : b < a :=
  TreeR.lt_trans (by rw [add_comm];exact above z.pos) z.ba

theorem under {t e : F} (z : Zones a b c d) (hu : Tail x a X)
    (hv : Tail x b Y) (hw : Tail x c Z) (hh : Tail x t e)
    (h : t < c) : shape X Y Z * e = e := by
  rw [shape,right_distrib,right_distrib,neg_mul,
    hh.nest hu (TreeR.lt_trans h z.ca),hh.nest hv (TreeR.lt_trans h z.cb),
    hh.nest hw h,add_neg_cancel,zero_add]

theorem over {t e : F} (z : Zones a b c d) (hu : Tail x a X)
    (hv : Tail x b Y) (hw : Tail x c Z) (hh : Tail x t e)
    (h : a < t) : shape X Y Z * e = shape X Y Z := by
  rw [mul_comm,shape,left_distrib,left_distrib,mul_neg,
    hu.nest hh h,hv.nest hh (TreeR.lt_trans z.ba' h),hw.nest hh (TreeR.lt_trans z.ca h)]

theorem moved_gap {K : F} (z : Zones a b c d) (hu : Tail x a X)
    (hv : Tail x b Y) (hw : Tail x c Z) (t : Tail x (d+b) V) (w : Tail x (d+c) W)
    (k : (d+c < b ∧ K=Y) ∨ (b < d+c ∧ K=W)) :
    shape X Y Z * (V + -W) = V + -K := by
  have bt : b < d+b := by rw [add_comm];exact above z.pos
  have cw : c < d+c := by rw [add_comm];exact above z.pos
  have ab : d+c < a := TreeR.lt_trans (left_lt d z.cb) z.ba
  have r : Y*W = (Y+W) + -K := by
    rcases k with ⟨e,eq⟩|⟨e,eq⟩
    · rw [w.nest hv e,eq,add_right_comm,add_neg_cancel,zero_add]
    rw [mul_comm,hv.nest w e,eq,add_assoc,add_neg_cancel,add_zero]
  rw [shape,right_distrib,right_distrib,neg_mul,left_distrib,left_distrib,left_distrib,
    mul_neg,mul_neg,mul_neg,t.nest hu z.ba,w.nest hu ab,r,mul_comm Y V,hv.nest t bt,
    mul_comm Z V,hw.nest t (TreeR.lt_trans z.cb bt),mul_comm Z W,hw.nest w cw,
    add_neg_cancel,add_zero,neg_add,neg_neg,← add_assoc,add_assoc V,← neg_add,
    add_comm W Y,add_assoc V,← add_assoc (-(Y+W)),neg_add_cancel,zero_add]

theorem expand (X Y Z U V W r : F) :
    shape X Y Z * (𝟙 + -shape U V W) =
    (shape X Y Z + -(shape X Y Z * (r+U))) +
    shape X Y Z * ((r+V) + -(r+W)) + shape X Y Z * r := by
  generalize shape X Y Z = t
  rw [add_sub_add_left,add_right_comm (t + _),left_distrib t r U,
    neg_add,add_comm (-(t*r)),← add_assoc,restore,
    shape,neg_add,neg_add,neg_neg,add_assoc (-U),← add_assoc 𝟙,
    left_distrib t,left_distrib t,mul_one,mul_neg]

theorem exit {K E : F} (z : Zones a b c d)
    (hu : Tail x a X) (hv : Tail x b Y) (hw : Tail x c Z)
    (mu : Tail y a U) (mv : Tail y b V) (mw : Tail y c W) (step : Move x d y r)
    (k : (d+c < b ∧ K=Y) ∨ (b < d+c ∧ K=r+W))
    (top : (d+a < 𝟙 ∧ E=𝟘) ∨ (𝟙 < d+a ∧ E=r+U + -𝟙)) :
    shape X Y Z * (𝟙 + -shape U V W) = ((r+V) + -K) + (r + -E) := by
  have v := step.pull mv z.bp (TreeR.lt_trans z.ba z.top)
  have w := step.pull mw (TreeR.lt_trans z.pos z.dc)
    (TreeR.lt_trans (left_lt d z.cb) (TreeR.lt_trans z.ba z.top))
  have ee : shape X Y Z + -(shape X Y Z * (r+U)) = -E := by
    rcases top with ⟨e,eq⟩|⟨e,eq⟩
    · have h := step.pull mu (TreeR.lt_trans z.bp z.ba') e
      have j : a < d+a := by rw [add_comm];exact above z.pos
      rw [over z hu hv hw h j,add_neg_cancel,eq,neg_zero]
    have h := step.spill mu z.top e
    have hh := TreeR.add_lt_add_right (-𝟙) (left_lt d z.top)
    rw [add_assoc d 𝟙,add_neg_cancel,add_zero] at hh
    rw [eq,← under z hu hv hw h (TreeR.lt_trans hh z.dc),left_distrib _ (r+U) (-𝟙),
      mul_neg,mul_one,neg_add,neg_neg,add_comm]
  rw [expand,ee,moved_gap z hu hv hw v w k,under z hu hv hw step.mask z.dc,
    add_comm (-E),add_assoc,add_comm (-E)]

end CNNA.PaperELag.Long
