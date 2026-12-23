import Long11Mean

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
set_option maxHeartbeats 90000
set_option maxRecDepth 2400

theorem len : wide + -narrow = beta := by
  rw [wide,narrow,← mul_neg,← left_distrib,add_sub_add_left,neg_neg,left_distrib,half_split]

theorem totalWidth : wide + narrow = 𝟙 + p := by
  rw [wide,narrow,← left_distrib,add_add_add_comm,add_neg_cancel,add_zero,half_cancel]

theorem shortWidth : narrow + -p + -p = gap := by
  have t := totalWidth
  have e := congrArg (fun y => y + -p) t
  change wide+narrow + -p=𝟙+p + -p at e
  rw [add_assoc 𝟙,add_neg_cancel,add_zero,add_assoc] at e
  rw [gap,neg_add,← add_assoc,← e,add_comm wide,add_assoc _ wide,add_neg_cancel,add_zero]

theorem longWidth : narrow + p + -p = other := by
  have t := totalWidth
  rw [other,neg_add,neg_neg,← add_assoc,add_right_comm 𝟙,← t,add_comm wide,
    add_assoc narrow,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero]

theorem outside (h : 𝟘 < gap) : p + wide < 𝟙 := by
  rw [gap] at h
  have t := below h
  rwa [zero_add,add_comm] at t

theorem inner (h : 𝟘 < gap) : p < narrow + -p := by
  rw [← shortWidth] at h
  have t := below h
  rwa [zero_add] at t

theorem sizes {d : F} (h : Near d) (v : F) : d+(narrow+v) < wide+v := by
  have t := h.dip
  rw [← len] at t
  rw [← add_assoc]
  exact TreeR.add_lt_add_right _ (below t)

theorem leftZones {d : F} (h : Near d) : Zones (wide + -p) (narrow + -p) p d := by
  refine ⟨h.cut,inner h.room,sizes h _,?_,h.pos⟩
  have v := TreeR.add_lt_add_right (-p) (TreeR.lt_trans widths.2.2 (above (show 𝟘 < p from d_pos o)))
  rwa [add_assoc 𝟙,add_neg_cancel,add_zero] at v

theorem rightZones {d : F} (h : Near d) : Zones (wide + p) (narrow + p) p d := by
  refine ⟨h.cut,?_,sizes h _,?_,h.pos⟩
  · rw [add_comm];exact above widths.1
  rw [add_comm];exact outside h.room

def center (l i : TreeN) := s (i+i)+l
def x0 (l i : TreeN) := i+i+l
def cMask (l i : TreeN) := bit (cut (center l i))
def prior (mask : TreeN → Bool) (l i : TreeN) :=
  bit (mask (x0 l i)) + -bit (carry (x0 l i) u)
def later (mask : TreeN → Bool) (l i : TreeN) :=
  bit (carry (center l i) u) + bit (mask (s (center l i)))

theorem wideTail (i : TreeN) : Tail (D i) wide (bit (lower i)) :=
  sector_low D g beta (d_pos o) width beta_pos d_add d_range hg htest _

theorem narrowTail (i : TreeN) : Tail (D i) narrow (bit (upper i)) :=
  sector_high D g beta (d_pos o) width beta_pos d_add d_range hg htest _

theorem cTail (l i : TreeN) : Tail (phase l i) p (cMask l i) := by
  rw [cMask,cut_carry]
  exact (moveD _ u).mask

theorem priorTail (h : 𝟘 < gap) (l : TreeN) :
    Pattern l (wide + -p) (narrow + -p) p (prior lower l) (prior upper l) (cMask l) := by
  have v := below (inner h)
  have w := TreeR.lt_trans (above (x:=p) (d_pos o)) v
  have m (i : TreeN) : Move (D (x0 l i)) p (phase l i) (bit (carry (x0 l i) u)) := by
    have e := moveD (x0 l i) u
    rw [TreeN.add_one] at e
    unfold phase
    rw [TreeN.succ_add]
    exact e
  exact ⟨fun i => (m i).push (wideTail _) (TreeR.lt_trans w widths.2.1) widths.2.2,
    fun i => (m i).push (narrowTail _) w (TreeR.lt_trans widths.2.1 widths.2.2),cTail l⟩

theorem laterTail (h : 𝟘 < gap) (l : TreeN) :
    Pattern l (wide + p) (narrow + p) p (later lower l) (later upper l) (cMask l) := by
  have m (i : TreeN) := moveD (center l i) u
  rw [add_comm wide,add_comm narrow]
  refine ⟨fun i => ?_,fun i => ?_,cTail l⟩
  · have e := (m i).pull (wideTail _) (TreeR.lt_trans widths.1 widths.2.1) (outside h)
    rw [TreeN.add_one] at e
    exact e
  have e := (m i).pull (narrowTail _) widths.1 (TreeR.lt_trans (left_lt p widths.2.1) (outside h))
  rw [TreeN.add_one] at e
  exact e

end CNNA.PaperELag.Long
