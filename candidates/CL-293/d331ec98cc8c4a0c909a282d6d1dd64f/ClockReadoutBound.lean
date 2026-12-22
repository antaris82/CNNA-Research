import NativeMode
import ClockBranch

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ModeClock CNNA.PaperFNativeSampling
namespace CNNA.ClockReadoutBound

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def cellRate (q x : C) : F := compareRate x*q.1
def defect (q : C) : F := 𝟙+ -q.1

theorem nonneg_mul (a b : F) (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a*b := by
    have h := TreeR.mul_le_mul_of_nonneg_left ha hb
    rwa [mul_zero] at h

theorem normalized_rate (p m e : F) (x : C) (he : eigen p m e x)
        (hu : r173RotationUnit x) : e*compareRate x = m := by
    have h := rate_response _ _ _ x he
    change r173RotationNorm x = 𝟙 at hu
    rwa [hu,mul_one] at h

theorem cell_port_calibration (b : TreeN) (q w x : C)
        (he : eigen (shift b q) (gap b) w.2 x) (hu : r173RotationUnit x) :
        w.2*cellRate q x = gap b*q.1 ∧ w.2*compareRate x = gap b := by
    have hr := normalized_rate _ _ _ x he hu
    constructor
    · rw [cellRate,← mul_assoc,hr]
    · exact hr

theorem rest_equal (x : C) : cellRate U x = compareRate x := mul_one _

theorem native_clock_positive (b : TreeN) (q x : C) (e : F) (he0 : 𝟘 < e)
        (he : eigen (shift b q) (gap b) e x) (hu : r173RotationUnit x) :
        𝟘 < compareRate x := by
    have hh := normalized_rate _ _ _ x he hu
    apply c109_pos_of_mul_pos he0
    rw [mul_comm,hh]
    exact gap_pos b

theorem rate_le_one (x : C) (hu : r173RotationUnit x) : compareRate x ≤ 𝟙 := by
    change x.1*x.1+x.2*x.2 = 𝟙 at hu
    apply TreeR.le_of_not_lt
    intro hp
    have n := omegaReal_square_nonneg (x.1+ -x.2)
    have hpoly : (x.1+ -x.2)*(x.1+ -x.2) =
        (x.1*x.1+x.2*x.2)+ -compareRate x := by
      unfold compareRate
      let X := PE.var o
      let Y := PE.var (s o)
      exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
        ((X+ -Y)*(X+ -Y)) (X*X+Y*Y+ -(X*Y+X*Y)) = true from by decide +kernel)
    rw [hu] at hpoly
    have hz := TreeR.add_lt_add_right (-compareRate x) hp
    rw [add_neg_cancel,← hpoly] at hz
    exact TreeR.not_lt_of_le n hz

theorem native_defect_factor (q : C) (hq : r173RotationUnit q) :
        defect q + q.1*defect q = q.2*q.2 := by
    change q.1*q.1+q.2*q.2=𝟙 at hq
    have h : (𝟙+ -q.1)+q.1*(𝟙+ -q.1) = 𝟙+ -(q.1*q.1) := by
      let X := PE.var o
      exact polyCheck_sound (lookup [q.1]) (show polyCheck
        ((PE.one+ -X)+X*(PE.one+ -X)) (PE.one+ -(X*X)) = true from by decide +kernel)
    rw [defect,h,← hq,add_comm (q.1*q.1) (q.2*q.2),add_assoc,add_neg_cancel,add_zero]

theorem cell_diff (q x : C) : compareRate x + -cellRate q x = compareRate x*defect q := by
    rw [cellRate,defect,left_distrib,mul_one,mul_neg]

theorem cell_quadratic_window (q x : C) (K m : F)
        (hq : r173RotationUnit q) (hq0 : 𝟘 ≤ q.1) (hq1 : q.1 ≤ 𝟙)
        (hx0 : 𝟘 ≤ compareRate x) (hx1 : compareRate x ≤ 𝟙)
        (hcap : q.2*q.2 ≤ K*(m*m)) :
        𝟘 ≤ compareRate x + -cellRate q x ∧
        compareRate x + -cellRate q x ≤ K*(m*m) := by
    have hd := TreeR.add_le_add_right (-q.1) hq1
    rw [add_neg_cancel] at hd
    change 𝟘 ≤ defect q at hd
    have hh := TreeR.add_le_add_left (defect q) (nonneg_mul _ _ hq0 hd)
    rw [add_zero,native_defect_factor q hq] at hh
    have hmul := TreeR.mul_le_mul_of_nonneg_left hd hx1
    rw [mul_one,mul_comm (defect q)] at hmul
    rw [cell_diff]
    exact ⟨nonneg_mul _ _ hx0 hd,TreeR.le_trans hmul (TreeR.le_trans hh hcap)⟩

theorem actual_cell_quadratic (b : TreeN) (q x : C) (e K : F)
        (hq : r173RotationUnit q) (hq0 : 𝟘 ≤ q.1) (hu : r173RotationUnit x)
        (he0 : 𝟘 < e) (he : eigen (shift b q) (gap b) e x)
        (hcap : q.2*q.2 ≤ K*(gap b*gap b)) :
        𝟘 ≤ compareRate x + -cellRate q x ∧
        compareRate x + -cellRate q x ≤ K*(gap b*gap b) :=
    cell_quadratic_window q x K (gap b) hq hq0 (unit_coord_bounds q hq).1
      (TreeR.le_of_lt (native_clock_positive b q x e he0 he hu)) (rate_le_one x hu) hcap

theorem band_edge_readings (b : TreeN) :
        cellRate edgeOfBand (spinor b) = 𝟘 ∧
        compareRate (spinor b) = gap b ∧ 𝟘 < gap b :=
    ⟨mul_zero _,spinor_rate b,gap_pos b⟩

theorem cancel_scale {a x y : F} (ha : 𝟘 < a) (hx : a*x ≤ a*y) : x ≤ y := by
    apply TreeR.le_of_not_lt
    intro hh
    exact TreeR.not_lt_of_le hx (TreeR.mul_lt_mul_of_pos_left ha hh)

theorem cancel_scale_eq {a x y : F} (ha : 𝟘 < a) (hx : a*x = a*y) : x = y := by
    apply TreeR.le_antisymm
    · apply cancel_scale ha
      rw [hx]
      exact TreeR.le_refl _
    · apply cancel_scale ha
      rw [hx]
      exact TreeR.le_refl _

theorem phase_reference (a k h v t : F) (hh : 𝟘 < h) (hs : h*h = a*a+k*k)
        (hv : h*v = k) (ht : h*t = a) : h + -(k*v) = a*t :=
    cancel_scale_eq hh (CNNA.ClockBranch.phase_clock_core a k h v t hs hv ht)

def Enclosed (x y r : F) : Prop := x ≤ y+r ∧ y ≤ x+r

theorem enclose_neg_one {x y r : F} (h : y ≤ x+r) : -x ≤ -y+r := by
    have hh := TreeR.add_le_add_right (-y+ -x) h
    rw [← add_assoc y,add_neg_cancel,zero_add,add_comm (-y) (-x),add_add_add_comm,
      add_neg_cancel,zero_add,add_comm r (-y)] at hh
    exact hh

theorem enclose_neg {x y r : F} (h : Enclosed x y r) : Enclosed (-x) (-y) r :=
    ⟨enclose_neg_one h.2,enclose_neg_one h.1⟩

theorem enclose_add {x y u v r t : F} (h : Enclosed x y r) (k : Enclosed u v t) :
        Enclosed (x+u) (y+v) (r+t) := by
    constructor
    · have a := TreeR.add_le_add h.1 k.1
      rwa [add_add_add_comm] at a
    · have a := TreeR.add_le_add h.2 k.2
      rwa [add_add_add_comm] at a

theorem transported_window (a k h v t ω j P r e : F)
        (ha : 𝟘 < a) (hh : 𝟘 < h) (hs : h*h = a*a+k*k)
        (hv : h*v = k) (ht : h*t = a) (hp : a*P = ω + -(k*j))
        (hω : Enclosed ω h (a*r)) (hj : Enclosed (k*j) (k*v) (a*e)) :
        Enclosed P t (r+e) := by
    have hcomb := enclose_add hω (enclose_neg hj)
    rw [← hp,phase_reference a k h v t hh hs hv ht,← left_distrib] at hcomb
    refine ⟨cancel_scale ha ?_,cancel_scale ha ?_⟩
    · rw [left_distrib]
      exact hcomb.1
    · rw [left_distrib]
      exact hcomb.2

end CNNA.ClockReadoutBound
