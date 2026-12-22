import CollisionMargin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ModeClock CNNA.PaperFNativeSampling CNNA.ClockReadoutBound
namespace CNNA.SignedCollisionPhase

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem signed_calibrated (b : TreeN) (q x : C) (e : F)
        (he : eigen (shift b q) (gap b) e x) (hu : r173RotationUnit x) :
        (cl104A b*cellRate q x)*e = gap b*traceHalf b q := by
    have h := (cell_port_calibration b q (traceHalf b q,e) x he hu).1
    rw [mul_assoc,mul_comm (cellRate q x) e,h,traceHalf,← mul_assoc,
        mul_comm (cl104A b) (gap b),mul_assoc]

theorem oriented_unique (c e d f m k : F)
        (hu : c*c+e*e=𝟙) (hv : d*d+f*f=𝟙)
        (he : 𝟘 < e) (hf : 𝟘 < f) (hm : 𝟘 < m)
        (h1 : k*e=m*c) (h2 : k*f=m*d) : c=d ∧ e=f := by
    have hcross : c*f=d*e := by
      apply TreeR.mul_left_cancel_of_apart (Or.inr hm)
      rw [← mul_assoc,← h1,mul_assoc,mul_comm e f,← mul_assoc,h2,mul_assoc]
    have hh := congrArg (fun t : F => t*t) hcross
    rw [mul_mul_mul_comm c f c,mul_mul_mul_comm d e d] at hh
    have hs : f*f=e*e := calc
      f*f = (c*c+e*e)*(f*f) := by rw [hu,one_mul]
      _ = (d*d+f*f)*(e*e) := by rw [right_distrib,hh,mul_comm (e*e) (f*f),← right_distrib]
      _ = e*e := by rw [hv,one_mul]
    have hz : (f+e)*(f+ -e)=𝟘 := by
      have hp : (f+e)*(f+ -e)=f*f+ -(e*e) := by
        let U := PE.var o
        let V := PE.var (s o)
        exact polyCheck_sound (lookup [f,e]) (show polyCheck
          ((U+V)*(U+ -V)) (U*U+ -(V*V)) = true from by decide +kernel)
      rw [hp,hs,add_neg_cancel]
    have hne := TreeR.ne_of_apart (Or.inr (CNNA.CollisionMargin.sum_pos hf he))
    have hfe : f=e := eq_of_add_neg_eq_zero (TreeR.eq_zero_of_mul_eq_zero_of_ne hne hz)
    subst f
    have hc : c=d := by
      apply TreeR.mul_left_cancel_of_apart (Or.inr he)
      rw [mul_comm e c,mul_comm e d,hcross]
    exact ⟨hc,rfl⟩

theorem measured_phase (b : TreeN) (q r x y : C) (e f : F)
        (hq : r173RotationUnit q) (hr : r173RotationUnit r)
        (he : 𝟘 < e) (hf : 𝟘 < f)
        (hx : eigen (shift b q) (gap b) e x) (hy : eigen (shift b r) (gap b) f y)
        (ux : r173RotationUnit x) (uy : r173RotationUnit y)
        (h : cellRate q x=cellRate r y) :
        CNNA.BandLock.temporal b q e = CNNA.BandLock.temporal b r f := by
    have h1 := CNNA.BandLock.on_time (show CNNA.BandLock.onBand b q e from ⟨hq,he,mode_shell _ _ _ _ hx ux⟩)
    have h2 := CNNA.BandLock.on_time (show CNNA.BandLock.onBand b r f from ⟨hr,hf,mode_shell _ _ _ _ hy uy⟩)
    have a := signed_calibrated b q x e hx ux
    have z := signed_calibrated b r y f hy uy
    rw [← h] at z
    obtain ⟨hc,hs⟩ := oriented_unique _ _ _ _ (gap b) _ h1.1 h2.1 he hf (gap_pos b) a z
    exact Prod.ext hc hs

def mirror (q : C) : C := (-q.1,q.2)

theorem mirror_unit (q : C) (h : r173RotationUnit q) : r173RotationUnit (mirror q) := by
    change (-q.1)*(-q.1)+q.2*q.2=𝟙
    rw [r67C_id7]
    exact h

theorem mirror_read (b : TreeN) (q x : C) :
        shift b (mirror q)=shift b q ∧
        traceHalf b (mirror q)= -traceHalf b q ∧
        cellRate (mirror q) x= -cellRate q x := by
    refine ⟨rfl,?_,?_⟩
    · change cl104A b*(-q.1)= -(cl104A b*q.1)
      rw [mul_neg]
    · change compareRate x*(-q.1)= -(compareRate x*q.1)
      rw [mul_neg]

theorem mirror_same_mode (b : TreeN) (q x : C) (e : F)
        (h : eigen (shift b q) (gap b) e x) :
        eigen (shift b (mirror q)) (gap b) e x :=
    h

theorem distinct_signed_read (b : TreeN) (q x : C) (e : F)
        (hq : 𝟘 < q.1) (he : 𝟘 < e)
        (hx : eigen (shift b q) (gap b) e x) (hu : r173RotationUnit x) :
        𝟘 < cellRate q x ∧ cellRate (mirror q) x < 𝟘 := by
    have ht : 𝟘 < cellRate q x := TreeR.mul_pos (native_clock_positive b q x e he hx hu) hq
    refine ⟨ht,?_⟩
    rw [(mirror_read b q x).2.2]
    have hh := TreeR.add_lt_add_right (-cellRate q x) ht
    rwa [zero_add,add_neg_cancel] at hh

end CNNA.SignedCollisionPhase
