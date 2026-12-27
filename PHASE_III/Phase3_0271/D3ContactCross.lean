import Phase3_0271.D3CrossIncrement

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAlgorithm CNNA.PaperETemporal
open CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.DoseProfile
open CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.ActualCrossBounds CNNA.PaperEWaiting.ActualCross
open CNNA.PaperEWaiting.CrossIncrement CNNA.PaperEWaiting.CrossExist CNNA.PaperEWaiting.ChordWidth
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperERegeneration CNNA.PaperELag

namespace CNNA.PaperEWaiting.ContactCross

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half

def profile (i : Bool) (p f : Q) (x y : F) : F := center i (halfQ*(p+f)) + signal i f x y

theorem profile_increment (i : Bool) (p f h : Q) (x y : F) :
    profile i p f x y + -profile i p h x y = ofQ (f+ -h)*unitWeight i y := by
  unfold profile center signal cB unitWeight
  rw [ofQ_add,ofQ_neg]
  have eh : ∀ q : Q, ofQ (halfQ*(p+q)) = H*(ofQ p+ofQ q) := by
    intro q
    rw [ofQ_mul,ofQ_add,halfR_agree]
  rw [eh,eh]
  let A := PE.var o
  let Qr := PE.var (s o)
  let X := PE.var (s (s o))
  let Y := PE.var (s (s (s o)))
  let T := PE.var (s (s (s (s o))))
  let B := PE.var (s (s (s (s (s o)))))
  let C := PE.var (s (s (s (s (s (s o))))))
  let P := PE.var (s (s (s (s (s (s (s o)))))))
  let U := PE.one
  cases i
  · simp only [sign,ite_eq_right (by decide : ¬ false = true),ofQ_add,ofQ_neg,ofQ_mul,halfR_agree]
    exact polyCheck_sound (lookup [cA false,ofQ quarterQ,x,y,H,ofQ f,ofQ h,ofQ p]) (show polyCheck
      ((T*(P+B)+ -A+(A*X+(T*B+ -Qr)*Y)) + -(T*(P+C)+ -A+(A*X+(T*C+ -Qr)*Y)))
      ((B+ -C)*(T*(U+Y))) = true from by decide +kernel)
  · simp only [sign]
    exact polyCheck_sound (lookup [cA true,ofQ quarterQ,x,y,H,ofQ f,ofQ h,ofQ p]) (show polyCheck
      ((T*(P+B)+ -A+(A*X+(-(T*B+ -Qr))*Y)) + -(T*(P+C)+ -A+(A*X+(-(T*C+ -Qr))*Y)))
      ((B+ -C)*(T*(U+ -Y))) = true from by decide +kernel)

theorem early_profile_cross (i : Bool) : ∃ x y : F, x*x+y*y=𝟙 ∧
    profile i (parity i) earlyQ x y = ofQ (parity i) ∧
    𝟘 < slope i earlyQ x y := early_crossing i

private theorem final_B (i : Bool) : cB i 𝟙 = ofQ (sign i quarterQ) := by
  have h : halfQ*(𝟙:Q)+ -quarterQ = quarterQ := by
    rw [mul_one,← quarter_double,add_assoc,add_neg_cancel,add_zero]
  rw [cB,h]

private theorem final_B_sq_pos (i : Bool) : 𝟘 < cB i 𝟙*cB i 𝟙 := by
  have h := ofQ_lt_ofQ quarter_pos
  rw [ofQ_zero] at h
  cases i
  · rw [final_B]
    exact TreeR.mul_pos h h
  · rw [final_B]
    change 𝟘 < ofQ (-quarterQ)*ofQ (-quarterQ)
    rw [ofQ_neg,neg_mul_neg]
    exact TreeR.mul_pos h h

theorem late_profile_cross (i : Bool) : ∃ x y : F, x*x+y*y=𝟙 ∧
    profile i 𝟙 𝟙 x y = 𝟙 ∧ 𝟘 < slope i 𝟙 x y := by
  let a := cA i
  let b := cB i 𝟙
  have h : a*a < a*a+b*b := above (final_B_sq_pos i)
  have hp := TreeR.lt_of_le_of_lt (c109_mul_self_nonneg a) h
  obtain ⟨x,y,hn,hs,ht⟩ := circle_cross_exists a b a h hp
  refine ⟨x,y,hn,?_,ht⟩
  have eq : halfQ*((𝟙:Q)+𝟙)=𝟙 := by rw [left_distrib,mul_one,half_double]
  unfold profile center signal
  rw [eq,ofQ_one,show cA i*x+cB i 𝟙*y=cA i from hs,add_assoc,neg_add_cancel,add_zero]

private theorem strict_increment (v : Q) (hv : 𝟘 < v) (hu : v < 𝟙) {w : F}
    (hw : 𝟘 < w) (hwu : w < 𝟙) : 𝟘 < ofQ v*w ∧ ofQ v*w < 𝟙 := by
  have hp := ofQ_lt_ofQ hv
  rw [ofQ_zero] at hp
  have ht := ofQ_lt_ofQ hu
  rw [ofQ_one] at ht
  have h := TreeR.mul_lt_mul_of_pos_left hp hwu
  rw [mul_one] at h
  exact ⟨TreeR.mul_pos hp hw,TreeR.lt_trans h ht⟩

private theorem preceding_bounds {r t d : F} (e : t + -r = d)
    (hp : 𝟘 < d) (hu : d < 𝟙) : t+ -𝟙 < r ∧ r < t := by
  have he := congrArg (fun q : F => q+r) e
  rw [add_assoc,neg_add_cancel,add_zero] at he
  have h := TreeR.add_lt_add_right r hp
  rw [zero_add,← he] at h
  have j := TreeR.add_lt_add_right r hu
  rw [← he,add_comm 𝟙 r] at j
  have k := TreeR.add_lt_add_right (-(𝟙:F)) j
  rw [add_assoc,add_neg_cancel,add_zero] at k
  exact ⟨k,h⟩

theorem early_live_cross (i : Bool) : ∃ x y : F, x*x+y*y=𝟙 ∧
    profile i (parity i) earlyQ x y = ofQ (parity i) ∧
    𝟘 < slope i earlyQ x y ∧
    ofQ (parity i)+ -𝟙 < profile i (parity i) 𝟘 x y ∧
    profile i (parity i) 𝟘 x y < ofQ (parity i) := by
  obtain ⟨x,y,hn,hc,hs⟩ := early_profile_cross i
  have h := crossing_weight i earlyQ (earlyCenter i) (parity i) x y hn hc
  have he := profile_increment i (parity i) earlyQ 𝟘 x y
  rw [neg_zero,add_zero,hc] at he
  have hp := strict_increment earlyQ splitQ_pos.1 CNNA.PaperELimit.early_upper h.1 h.2
  exact ⟨x,y,hn,hc,hs,preceding_bounds he hp.1 hp.2⟩

theorem late_live_cross (i : Bool) : ∃ x y : F, x*x+y*y=𝟙 ∧
    profile i 𝟙 𝟙 x y = 𝟙 ∧ 𝟘 < slope i 𝟙 x y ∧
    𝟘 < profile i 𝟙 earlyQ x y ∧ profile i 𝟙 earlyQ x y < 𝟙 := by
  obtain ⟨x,y,hn,hc,hs⟩ := late_profile_cross i
  have h := crossing_weight i 𝟙 (halfQ*(𝟙+𝟙)) 𝟙 x y hn (by rw [ofQ_one]; exact hc)
  have he := profile_increment i 𝟙 𝟙 earlyQ x y
  have hh : (𝟙:Q)+ -earlyQ=lateQ := by
    calc
      (𝟙:Q)+ -earlyQ=(earlyQ+lateQ)+ -earlyQ := congrArg (fun q : Q => q+ -earlyQ) splitQ.symm
      _=lateQ := by rw [add_right_comm,add_neg_cancel,zero_add]
  rw [hh,hc] at he
  have hu : lateQ < 𝟙 := by
    have ht := TOField.lt_add_of_pos_right (x:=lateQ) splitQ_pos.1
    rwa [add_comm,splitQ] at ht
  have hp := strict_increment lateQ splitQ_pos.2 hu h.1 h.2
  have hb := preceding_bounds he hp.1 hp.2
  rw [add_neg_cancel] at hb
  exact ⟨x,y,hn,hc,hs,hb⟩

end CNNA.PaperEWaiting.ContactCross
