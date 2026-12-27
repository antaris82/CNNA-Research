import Phase3_0271.D3Crossing
import Phase3_0271.LagCarry
import Phase3_0267.ContactMargin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperELimit CNNA.PaperECarry CNNA.PaperEAlgorithm
open CNNA.PaperEWaiting.Crossing

namespace CNNA.PaperEWaiting.DoseProfile

local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "w" => r162SevenQ
local notation "S" => r162SqrtSevenReal

def C (k : TreeN) : Q := (phaseOrbit (k+k)).1
def Y (k : TreeN) : Q := (phaseOrbit (k+k)).2
def coeff : Q := threeQuarterQ * sevenInv
def sign (i : Bool) (x : Q) : Q := if i then -x else x
def share (early : Bool) : Q := if early then earlyQ else 𝟙

theorem norm (j : Child (r248Arity o)) (k : TreeN) :
    (phaseOrbit k).1*(phaseOrbit k).1 + w*(phaseOrbit k).2*(phaseOrbit k).2 = 𝟙 := by
    let a := (phaseOrbit k).1
    let b := (phaseOrbit k).2
    have he : (ofQ b*S)*(ofQ b*S) = ofQ (w*b*b) := by
      rw [mul_mul_mul_comm,r162SqrtSevenReal_square,ofQ_mul,ofQ_mul,mul_comm (ofQ w),mul_assoc]
      exact polyCheck_sound (lookup [ofQ b,ofQ w]) (show polyCheck ((PE.var o)*((PE.var o)*(PE.var (s o)))) (((PE.var o)*(PE.var (s o)))*(PE.var o)) = true from by decide +kernel)
    have h := phase_unit j k
    change ofQ a*ofQ a + (ofQ b*S)*(ofQ b*S) = 𝟙 at h
    rw [he,← ofQ_mul,← ofQ_add,← ofQ_one] at h
    exact ofQ_injective h

private theorem back_y (k : TreeN) :
    (phaseOrbit k).2 = phaseC*(phaseOrbit (s k)).2 + -(quarterQ*(phaseOrbit (s k)).1) := by
    let a := (phaseOrbit k).1
    let b := (phaseOrbit k).2
    change b = phaseC*(quarterQ*a+phaseC*b) + -(quarterQ*(phaseC*a + -(quarterQ*w*b)))
    let A := PE.var o
    let B := PE.var (s o)
    let R := PE.var (s (s o))
    let T := PE.var (s (s (s o)))
    let W := PE.var (s (s (s (s o))))
    have hp := polyCheck_sound (lookup [a,b,phaseC,quarterQ,w]) (show polyCheck
        (R*(T*A+R*B) + -(T*(R*A + -(T*W*B)))) ((R*R+T*T*W)*B) = true from by decide +kernel)
    change phaseC*(quarterQ*a+phaseC*b) + -(quarterQ*(phaseC*a + -(quarterQ*w*b))) =
      (phaseC*phaseC+quarterQ*quarterQ*w)*b at hp
    rw [phase_coeff_norm,one_mul] at hp
    exact hp.symm

private theorem c_coeff : phaseC = -(coeff*w) := by
    unfold phaseC coeff sevenInv
    rw [mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos r162SevenQ_pos),mul_one]

theorem prefix_profile (j : Child (r248Arity o)) (k : TreeN) :
    (weightPrefix weight k).2 = -coeff+coeff*C k + -(quarterQ*Y k) := by
    cases k with
    | nil =>
      change (𝟘 : Q) = -coeff+coeff*𝟙 + -(quarterQ*𝟘)
      rw [mul_one,neg_add_cancel,mul_zero,neg_zero,add_zero]
    | cons x k =>
      cases x
      change (weightPrefix weight (s k)).2 = _
      rw [prefix_second,back_y]
      have ha2 : (phaseOrbit (s k+s k)).1 = (phaseOrbit (s k)).1*(phaseOrbit (s k)).1 + -(w*(phaseOrbit (s k)).2*(phaseOrbit (s k)).2) := (phase_add (s k) (s k)).1
      have hb2 : (phaseOrbit (s k+s k)).2 = (phaseOrbit (s k)).2*(phaseOrbit (s k)).1+(phaseOrbit (s k)).1*(phaseOrbit (s k)).2 := (phase_add (s k) (s k)).2
      change _ = -coeff+coeff*(phaseOrbit (s k+s k)).1 + -(quarterQ*(phaseOrbit (s k+s k)).2)
      rw [ha2,hb2,c_coeff]
      let a := (phaseOrbit (s k)).1
      let b := (phaseOrbit (s k)).2
      have hn : a*a+w*b*b = 𝟙 := norm j (s k)
      have ha := congrArg (fun t : Q => t + -(w*b*b)) hn
      rw [add_assoc,add_neg_cancel,add_zero] at ha
      change (𝟙+𝟙)*((-(coeff*w)*b + -(quarterQ*a))*b) =
        -coeff+coeff*(a*a + -(w*b*b)) + -(quarterQ*(b*a+a*b))
      rw [ha]
      let A := PE.var o
      let B := PE.var (s o)
      let R := PE.var (s (s o))
      let T := PE.var (s (s (s o)))
      let W := PE.var (s (s (s (s o))))
      let U := PE.one
      exact polyCheck_sound (lookup [a,b,coeff,quarterQ,w]) (show polyCheck
        ((U+U)*((-(R*W)*B + -(T*A))*B))
        (-R+R*(U+ -(W*B*B)+ -(W*B*B)) + -(T*(B*A+A*B))) = true from by decide +kernel)

theorem counter_prefix (k : TreeN) :
    (weightPrefix counterWeight k).2 = -(weightPrefix weight k).2 := by
    induction k with
    | nil => change (𝟘:Q) = -𝟘; rw [neg_zero]
    | cons x k ih =>
      cases x
      change (weightPrefix counterWeight k).2 + -((phaseOrbit k).1*(phaseOrbit k).2) =
        -((weightPrefix weight k).2+(phaseOrbit k).1*(phaseOrbit k).2)
      rw [ih,neg_add]

def partialDose (i : Bool) (f : Q) (k : TreeN) : Quad :=
    qadd (weightPrefix (feed i) k) (portion f (feed i k))

theorem actual_dose (i early : Bool) (k : TreeN) :
    partialDose i (share early) k = input i early k := by
    cases early
    · unfold partialDose share input
      change qadd (weightPrefix (feed i) k) (portion 𝟙 (feed i k)) =
        qadd (weightPrefix (feed i) k) (feed i k)
      have h : portion 𝟙 (feed i k) = feed i k := by
        unfold portion
        rw [one_mul,one_mul]
      rw [h]
    · rfl

theorem dose_first (i : Bool) (f : Q) (k : TreeN) :
    (partialDose i f k).1 = (natCast k : Q)*halfQ + f*halfQ := by
    unfold partialDose qadd portion
    dsimp only
    rw [prefix_first_channel]
    cases i <;> rfl

private theorem half_product (f a b : Q) :
    f*(a*b) = (halfQ*f)*(b*a+a*b) := by
    rw [mul_comm b a,left_distrib,← right_distrib,← right_distrib,half_double,one_mul]

theorem dose_second (j : Child (r248Arity o)) (i : Bool) (f : Q) (k : TreeN) :
    (partialDose i f k).2 = sign i
      (-coeff+coeff*C k + (halfQ*f + -quarterQ)*Y k) := by
    have hprofile := prefix_profile j k
    have hpart : f*((phaseOrbit k).1*(phaseOrbit k).2) = (halfQ*f)*Y k := by
      have hb : (phaseOrbit (k+k)).2 = (phaseOrbit k).2*(phaseOrbit k).1+(phaseOrbit k).1*(phaseOrbit k).2 := (phase_add k k).2
      rw [Y,hb]
      exact half_product _ _ _
    have hc : -coeff+coeff*C k + -(quarterQ*Y k) + (halfQ*f)*Y k =
        -coeff+coeff*C k + (halfQ*f + -quarterQ)*Y k := by
      rw [right_distrib,neg_mul,add_assoc,add_comm (-(quarterQ*Y k))]
    cases i
    · change (weightPrefix weight k).2 + f*((phaseOrbit k).1*(phaseOrbit k).2) =
          -coeff+coeff*C k + (halfQ*f + -quarterQ)*Y k
      rw [hprofile,hpart,hc]
    · change (weightPrefix counterWeight k).2 + f*(-((phaseOrbit k).1*(phaseOrbit k).2)) =
          -(-coeff+coeff*C k + (halfQ*f + -quarterQ)*Y k)
      rw [counter_prefix,hprofile,mul_neg,hpart,← neg_add,hc]

theorem actual_profile (j : Child (r248Arity o)) (i early : Bool) (k : TreeN) :
    let f := share early
    input i early k =
      ((natCast k : Q)*halfQ + f*halfQ,
        sign i (-coeff+coeff*C k + (halfQ*f + -quarterQ)*Y k)) := by
    rw [← actual_dose]
    exact Prod.ext (dose_first i _ k) (dose_second j i _ k)

end CNNA.PaperEWaiting.DoseProfile
