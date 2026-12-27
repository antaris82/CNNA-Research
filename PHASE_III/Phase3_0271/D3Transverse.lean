import Phase3_0271.D3DoseProfile

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAlgorithm
open CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.DoseProfile

namespace CNNA.PaperEWaiting.Transverse

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "S" => r162SqrtSevenReal

def cA (i : Bool) : F := ofQ (offset i)*S
def cB (i : Bool) (f : Q) : F := ofQ (sign i (halfQ*f + -quarterQ))
def center (i : Bool) (t : Q) : F := ofQ t + -cA i
def signal (i : Bool) (f : Q) (x y : F) : F := cA i*x + cB i f*y
def slope (i : Bool) (f : Q) (x y : F) : F := cB i f*x + -(cA i*y)

private theorem offset_sign (i : Bool) : offset i = sign i coeff := by cases i <;> rfl

theorem coeff_radius (i : Bool) (f : Q) :
    cA i*cA i + cB i f*cB i f = ofQ (radiusSquared f) := by
    have hA : cA i*cA i = ofQ ((offset i*offset i)*r162SevenQ) := by
      unfold cA
      rw [mul_mul_mul_comm,r162SqrtSevenReal_square,← ofQ_mul,← ofQ_mul]
    have hB : cB i f*cB i f = ofQ (quarterQ*((f+ -halfQ)*(f+ -halfQ))) := by
      have e : halfQ*f + -quarterQ = halfQ*(f+ -halfQ) := by
        rw [left_distrib,mul_neg,half_square]
      have hsquare : (halfQ*f + -quarterQ)*(halfQ*f + -quarterQ) =
          quarterQ*((f+ -halfQ)*(f+ -halfQ)) := by
        rw [e,mul_mul_mul_comm,half_square]
      unfold cB
      rw [← ofQ_mul]
      cases i
      · change ofQ ((halfQ*f + -quarterQ)*(halfQ*f + -quarterQ)) = _
        rw [hsquare]
      · change ofQ ((-(halfQ*f + -quarterQ))*(-(halfQ*f + -quarterQ))) = _
        rw [neg_mul_neg,hsquare]
    rw [hA,hB,← ofQ_add,← radius_identity]

theorem signal_slope (i : Bool) (f : Q) (x y : F)
    (hn : x*x+y*y = 𝟙) :
    signal i f x y * signal i f x y + slope i f x y * slope i f x y =
      ofQ (radiusSquared f) := by
    let a := cA i
    let b := cB i f
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    have e := polyCheck_sound (lookup [a,b,x,y]) (show polyCheck
      ((A*X+B*Y)*(A*X+B*Y) + (B*X+ -(A*Y))*(B*X+ -(A*Y)))
      ((A*A+B*B)*(X*X+Y*Y)) = true from by decide +kernel)
    change signal i f x y * signal i f x y + slope i f x y * slope i f x y = (a*a+b*b)*(x*x+y*y) at e
    rw [hn,mul_one,show a*a+b*b = ofQ (radiusSquared f) from coeff_radius i f] at e
    exact e

private theorem crossing_value (i : Bool) (f t a : Q) (x y : F)
    (h : center i t + signal i f x y = ofQ a) :
    signal i f x y = eval (a+ -t,offset i) := by
    have e := congrArg (fun q : F => q + -center i t) h
    rw [add_right_comm (center i t),add_neg_cancel,zero_add] at e
    rw [e,center,neg_add,neg_neg,eval,ofQ_add,ofQ_neg,cA,add_assoc]

theorem crossing_apart (i : Bool) (f t a : Q) (x y : F)
    (hf : f ≠ halfQ) (hn : x*x+y*y = 𝟙)
    (h : center i t + signal i f x y = ofQ a) :
    RApart (slope i f x y) 𝟘 := by
    let q : Quad := (a+ -t,offset i)
    have hv : signal i f x y = eval q := crossing_value i f t a x y h
    let d := qadd (qconst (radiusSquared f)) (qneg (product q q))
    have hd : eval d ≠ 𝟘 := by
      intro hz
      have he := hz
      unfold d at he
      rw [eval_add,eval_const,eval_neg] at he
      have ee := eq_of_add_neg_eq_zero he
      exact no_tangent i (a+ -t) f hf ee.symm
    have hp := eval_apart_zero d hd
    have eq : eval d = slope i f x y*slope i f x y := by
      unfold d
      rw [eval_add,eval_const,eval_neg,product_eval,← hv,← signal_slope i f x y hn,
        add_right_comm,add_neg_cancel,zero_add]
    rw [eq] at hp
    exact apart_of_apart_mul_left hp

theorem actual_reading (j : Child (r248Arity o)) (i early : Bool) (k : TreeN) :
    let f := share early
    let t := (natCast k : Q)*halfQ + f*halfQ
    eval (CNNA.PaperELimit.input i early k) =
      center i t + signal i f (ofQ (C k)) (ofQ (Y k)*S) := by
    dsimp only
    rw [actual_profile j i early k]
    rw [center,signal,cA,cB,offset_sign]
    let f := share early
    let t := (natCast k : Q)*halfQ+f*halfQ
    let a := ofQ coeff
    let b := ofQ (halfQ*f+ -quarterQ)
    let x := ofQ (C k)
    let y := ofQ (Y k)
    let q := ofQ t
    cases i
    · change q + ofQ (-coeff+coeff*C k+(halfQ*f+-quarterQ)*Y k)*S =
        q + -(a*S) + (a*S*x + b*(y*S))
      rw [ofQ_add,ofQ_add,ofQ_neg,ofQ_mul,ofQ_mul]
      let A := PE.var o
      let B := PE.var (s o)
      let X := PE.var (s (s o))
      let Y := PE.var (s (s (s o)))
      let T := PE.var (s (s (s (s o))))
      let R := PE.var (s (s (s (s (s o)))))
      exact polyCheck_sound (lookup [a,b,x,y,q,S]) (show polyCheck
        (T+(-A+A*X+B*Y)*R) (T+ -(A*R) + (A*R*X+B*(Y*R))) = true from by decide +kernel)
    · change q + ofQ (-(-coeff+coeff*C k+(halfQ*f+-quarterQ)*Y k))*S =
        q + -(ofQ (-coeff)*S) + (ofQ (-coeff)*S*x + ofQ (-(halfQ*f+-quarterQ))*(y*S))
      rw [ofQ_neg,ofQ_add,ofQ_add,ofQ_neg,ofQ_mul,ofQ_mul,ofQ_neg]
      let A := PE.var o
      let B := PE.var (s o)
      let X := PE.var (s (s o))
      let Y := PE.var (s (s (s o)))
      let T := PE.var (s (s (s (s o))))
      let R := PE.var (s (s (s (s (s o)))))
      exact polyCheck_sound (lookup [a,b,x,y,q,S]) (show polyCheck
        (T + -(-A+A*X+B*Y)*R) (T+ -((-A)*R) + ((-A)*R*X+(-B)*(Y*R))) = true from by decide +kernel)

end CNNA.PaperEWaiting.Transverse
