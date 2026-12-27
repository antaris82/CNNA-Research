import Phase3_0271.D3ActualCross

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAlgorithm CNNA.PaperETemporal
open CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.DoseProfile
open CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.ActualCrossBounds CNNA.PaperEWaiting.ActualCross
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperERegeneration CNNA.PaperELag

namespace CNNA.PaperEWaiting.CrossIncrement

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "S" => r162SqrtSevenReal

private theorem offset_ne (i : Bool) : offset i ≠ 𝟘 := by
  intro h
  have h' := offset_double_ne i
  rw [h,add_zero] at h'
  exact h' rfl

private theorem signal_eval (i : Bool) (f t a : Q) (x y : F)
    (h : center i t + signal i f x y = ofQ a) :
    signal i f x y = eval (a+ -t,offset i) := by
  have e := congrArg (fun q : F => q + -center i t) h
  rw [add_right_comm (center i t),add_neg_cancel,zero_add] at e
  rw [e,center,neg_add,neg_neg,eval,ofQ_add,ofQ_neg,cA,add_assoc]

private theorem pole_apart (i : Bool) (f t a : Q) (x y : F)
    (h : center i t + signal i f x y = ofQ a) (b : Q) :
    RApart (signal i f x y + -ofQ b) 𝟘 := by
  let z : Quad := (a+ -t+ -b,offset i)
  have hz : eval z ≠ 𝟘 := fun h => offset_ne i (eval_injective_zero _ _ h).2
  have eq : eval z = signal i f x y + -ofQ b := by
    rw [signal_eval i f t a x y h]
    change ofQ (a+ -t+ -b) + ofQ (offset i)*S = ofQ (a+ -t)+ofQ (offset i)*S + -ofQ b
    rw [ofQ_add,ofQ_neg,add_right_comm]
  exact eq ▸ eval_apart_zero z hz

private theorem square_pos {x : F} (h : RApart x 𝟘) : 𝟘 < x*x := by
  rcases h with n|p
  · have t := TreeR.add_lt_add_right (-x) n
    rw [add_neg_cancel,zero_add] at t
    have u := TreeR.mul_pos t t
    rwa [neg_mul_neg] at u
  · exact TreeR.mul_pos p p

private theorem positive_gap (a b x y : F) (hn : x*x+y*y=𝟙)
    (ha : 𝟘 < a*a+b*b) (h : RApart (a*x+b*y + -b) 𝟘) : 𝟘 < 𝟙 + -y := by
  let d := a*x+b*y+ -b
  let r := b*x+ -(a*(y+ -𝟙))
  let A := PE.var o
  let B := PE.var (s o)
  let X := PE.var (s (s o))
  let Y := PE.var (s (s (s o)))
  let U := PE.one
  let D := A*X+B*Y+ -B
  let R := B*X+ -(A*(Y+ -U))
  have e := polyCheck_sound (lookup [a,b,x,y]) (show polyCheck
    (D*D+R*R) ((A*A+B*B)*((X*X+Y*Y)+U+ -(Y+Y))) = true from by decide +kernel)
  change d*d+r*r = (a*a+b*b)*((x*x+y*y)+𝟙+ -(y+y)) at e
  rw [hn,neg_add,add_add_add_comm] at e
  have hp : 𝟘 < d*d+r*r := TreeR.lt_of_lt_of_le (square_pos h) (by
    have t := TreeR.add_le_add_left (d*d) (c109_mul_self_nonneg r)
    rwa [add_zero] at t)
  rw [e,left_distrib,← right_distrib] at hp
  have hs : 𝟘 < (a*a+b*b)+(a*a+b*b) := TreeR.lt_trans ha (above ha)
  rw [mul_comm] at hp
  exact c109_pos_of_mul_pos hs hp

private theorem radius_pos (i : Bool) (f : Q) : 𝟘 < cA i*cA i+cB i f*cB i f := by
  have ha : 𝟘 < cA i*cA i := by
    cases i
    · change 𝟘 < A0*A0
      have h : 𝟘 < A0 := by
        have hq : 𝟘 < (threeQuarterQ*sevenInv : Q) := TOField.mul_pos threeQuarter_pos (TOField.inv_pos r162SevenQ_pos)
        have h' := ofQ_lt_ofQ hq
        rw [ofQ_zero] at h'
        exact TreeR.mul_pos h' r162SqrtSevenReal_pos
      exact TreeR.mul_pos h h
    · rw [signA,neg_mul_neg]
      have hq : 𝟘 < (threeQuarterQ*sevenInv : Q) := TOField.mul_pos threeQuarter_pos (TOField.inv_pos r162SevenQ_pos)
      have h' := ofQ_lt_ofQ hq
      rw [ofQ_zero] at h'
      have h : 𝟘 < A0 := TreeR.mul_pos h' r162SqrtSevenReal_pos
      exact TreeR.mul_pos h h
  have ht := TreeR.add_le_add_left (cA i*cA i) (c109_mul_self_nonneg (cB i f))
  rw [add_zero] at ht
  exact TreeR.lt_of_lt_of_le ha ht

theorem crossing_not_poles (i : Bool) (f t a : Q) (x y : F)
    (hn : x*x+y*y=𝟙) (h : center i t + signal i f x y = ofQ a) :
    𝟘 < 𝟙 + -y ∧ 𝟘 < 𝟙+y := by
  let b := sign i (halfQ*f + -quarterQ)
  have hb : cB i f = ofQ b := rfl
  have p := pole_apart i f t a x y h b
  rw [← hb] at p
  refine ⟨positive_gap (cA i) (cB i f) x y hn (radius_pos i f) p,?_⟩
  have q := pole_apart i f t a x y h (-b)
  rw [ofQ_neg,← hb,neg_neg] at q
  have e : cA i*x+ -(cB i f)*(-y) + -(-cB i f) = signal i f x y + cB i f := by
    rw [neg_mul_neg,neg_neg,signal]
  rw [← e] at q
  have hr : 𝟘 < cA i*cA i + (-cB i f)*(-cB i f) := by
    rw [neg_mul_neg]
    exact radius_pos i f
  have hn' : x*x+(-y)*(-y)=𝟙 := by rw [neg_mul_neg,hn]
  have t' := positive_gap (cA i) (-cB i f) x (-y) hn' hr q
  rwa [neg_neg] at t'

def unitWeight (i : Bool) (y : F) : F := H*(𝟙 + if i then -y else y)

theorem crossing_weight (i : Bool) (f t a : Q) (x y : F)
    (hn : x*x+y*y=𝟙) (h : center i t + signal i f x y = ofQ a) :
    𝟘 < unitWeight i y ∧ unitWeight i y < 𝟙 := by
  obtain ⟨h1,h2⟩ := crossing_not_poles i f t a x y hn h
  cases i
  · change 𝟘 < H*(𝟙+y) ∧ H*(𝟙+y) < 𝟙
    refine ⟨TreeR.mul_pos c109_half_pos h2,?_⟩
    have ht := TreeR.add_lt_add_right y h1
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at ht
    have hu := TreeR.add_lt_add_right 𝟙 ht
    rw [add_comm y 𝟙] at hu
    have hv := TreeR.mul_lt_mul_of_pos_left c109_half_pos hu
    rw [show H*((𝟙:F)+𝟙)=𝟙 from by rw [left_distrib,mul_one,c109_half_double]] at hv
    exact hv
  · change 𝟘 < H*(𝟙+ -y) ∧ H*(𝟙+ -y) < 𝟙
    refine ⟨TreeR.mul_pos c109_half_pos h1,?_⟩
    have ht := TreeR.add_lt_add_right (-y) h2
    rw [zero_add,add_assoc,add_neg_cancel,add_zero] at ht
    have hu := TreeR.add_lt_add_right 𝟙 ht
    rw [add_comm (-y) 𝟙] at hu
    have hv := TreeR.mul_lt_mul_of_pos_left c109_half_pos hu
    rw [show H*((𝟙:F)+𝟙)=𝟙 from by rw [left_distrib,mul_one,c109_half_double]] at hv
    exact hv

end CNNA.PaperEWaiting.CrossIncrement
