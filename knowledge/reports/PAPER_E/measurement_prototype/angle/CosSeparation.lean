import LagLimits

/-!
The constants in LagLimits are strictly separated from the independent
fair-trial product. All angle comparisons below use the native half-angle
identities and weak antitonicity. Write P=phi, B=beta and D=1/2.

1. For the double-angle polynomial T, one has T(3/4)=1/8,
   T(1/8)=-31/32, T(1/4)=-7/8 and T(cos(beta*pi)) ≤ -1/4.
   The last bound uses sqrt(7) ≥ 21/8.
2. A(31/32) ≤ P/2 < 1/8 ≤ A(7/8), since T(31/32) ≥ 3/4
   while T(7/8) ≤ 5/8 and T(5/8) < 0.
3. Hence 1-4P < 1-2A(1/4), so 2P > A(1/4).
   Also 2B ≥ 1-A(1/4). Therefore P+B>D. The first estimate in
   step 2 gives 1-4P ≤ P/2 < 2P, so 6P>1.

The first eight polynomial certificates reduce the identities modulo
2H-1 and R^2-7. The kernel checks the polynomial normal forms.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding CNNA.PaperECarry CNNA.PaperEAngle
namespace CNNA.PaperELag
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "H" => c109Half
local notation "R" => r162SqrtSevenReal
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem root : R*R = ((𝟙+𝟙+𝟙)*(𝟙+𝟙+𝟙) + -(𝟙+𝟙)) := by
  rw [r162SqrtSevenReal_square,r162SevenQ,r162ThreeQ,ofQ_add,ofQ_mul,ofQ_neg,ofQ_add,
    ofQ_add,ofQ_one]


private theorem pStep : ((H+H*H)*(H+H*H)+(H+H*H)*(H+H*H) + -𝟙) = (H*H*H) := by
  let h := PE.var TreeN.zero
  have hh : ((H+H*H)*(H+H*H)+(H+H*H)*(H+H*H) + -𝟙) = (H*H*H) + ((H+H + -𝟙)*((𝟙*H*H*H)+((𝟙+𝟙)*H*H)+((𝟙+𝟙)*H)+(𝟙))) :=
    polyCheck_sound (lookup [H,R]) (show polyCheck
      ((h+h*h)*(h+h*h)+(h+h*h)*(h+h*h) + -PE.one)
      ((h*h*h) + ((h+h + -PE.one)*((PE.one*h*h*h)+((PE.one+PE.one)*h*h)+((PE.one+PE.one)*h)+(PE.one)))) = true from by decide +kernel)
  rwa [c109_half_double,add_neg_cancel,zero_mul,add_zero] at hh

private theorem eStep : ((H*H*H)*(H*H*H)+(H*H*H)*(H*H*H) + -𝟙) = -(𝟙 + -(H*H*H*H*H)) := by
  let h := PE.var TreeN.zero
  have hh : ((H*H*H)*(H*H*H)+(H*H*H)*(H*H*H) + -𝟙) = -(𝟙 + -(H*H*H*H*H)) + ((H+H + -𝟙)*((𝟙*H*H*H*H*H))) :=
    polyCheck_sound (lookup [H,R]) (show polyCheck
      ((h*h*h)*(h*h*h)+(h*h*h)*(h*h*h) + -PE.one)
      (-(PE.one + -(h*h*h*h*h)) + ((h+h + -PE.one)*((PE.one*h*h*h*h*h)))) = true from by decide +kernel)
  rwa [c109_half_double,add_neg_cancel,zero_mul,add_zero] at hh

private theorem dStep : ((𝟙 + -(H*H*H*H*H))*(𝟙 + -(H*H*H*H*H))+(𝟙 + -(H*H*H*H*H))*(𝟙 + -(H*H*H*H*H)) + -𝟙) = (H+H*H)+((H*H*H)+((H*H*H*H*H)*(H*H*H*H*H)+(H*H*H*H*H)*(H*H*H*H*H))) := by
  let h := PE.var TreeN.zero
  have hh : ((𝟙 + -(H*H*H*H*H))*(𝟙 + -(H*H*H*H*H))+(𝟙 + -(H*H*H*H*H))*(𝟙 + -(H*H*H*H*H)) + -𝟙) = (H+H*H)+((H*H*H)+((H*H*H*H*H)*(H*H*H*H*H)+(H*H*H*H*H)*(H*H*H*H*H))) + ((H+H + -𝟙)*(((-(𝟙+𝟙))*H*H*H*H)+((-𝟙)*H*H*H)+((-𝟙)*H*H)+((-𝟙)*H)+((-𝟙)))) :=
    polyCheck_sound (lookup [H,R]) (show polyCheck
      ((PE.one + -(h*h*h*h*h))*(PE.one + -(h*h*h*h*h))+(PE.one + -(h*h*h*h*h))*(PE.one + -(h*h*h*h*h)) + -PE.one)
      ((h+h*h)+((h*h*h)+((h*h*h*h*h)*(h*h*h*h*h)+(h*h*h*h*h)*(h*h*h*h*h))) + ((h+h + -PE.one)*(((-(PE.one+PE.one))*h*h*h*h)+((-PE.one)*h*h*h)+((-PE.one)*h*h)+((-PE.one)*h)+((-PE.one))))) = true from by decide +kernel)
  rwa [c109_half_double,add_neg_cancel,zero_mul,add_zero] at hh

private theorem qStep : ((H*H)*(H*H)+(H*H)*(H*H) + -𝟙) = -(𝟙 + -(H*H*H)) := by
  let h := PE.var TreeN.zero
  have hh : ((H*H)*(H*H)+(H*H)*(H*H) + -𝟙) = -(𝟙 + -(H*H*H)) + ((H+H + -𝟙)*((𝟙*H*H*H))) :=
    polyCheck_sound (lookup [H,R]) (show polyCheck
      ((h*h)*(h*h)+(h*h)*(h*h) + -PE.one)
      (-(PE.one + -(h*h*h)) + ((h+h + -PE.one)*((PE.one*h*h*h)))) = true from by decide +kernel)
  rwa [c109_half_double,add_neg_cancel,zero_mul,add_zero] at hh

private theorem vStep : ((𝟙 + -(H*H*H))*(𝟙 + -(H*H*H))+(𝟙 + -(H*H*H))*(𝟙 + -(H*H*H)) + -𝟙) = H+(H*H*H*H*H) := by
  let h := PE.var TreeN.zero
  have hh : ((𝟙 + -(H*H*H))*(𝟙 + -(H*H*H))+(𝟙 + -(H*H*H))*(𝟙 + -(H*H*H)) + -𝟙) = H+(H*H*H*H*H) + ((H+H + -𝟙)*((𝟙*H*H*H*H*H)+((-(𝟙+𝟙))*H*H)+((-𝟙)*H)+((-𝟙)))) :=
    polyCheck_sound (lookup [H,R]) (show polyCheck
      ((PE.one + -(h*h*h))*(PE.one + -(h*h*h))+(PE.one + -(h*h*h))*(PE.one + -(h*h*h)) + -PE.one)
      (h+(h*h*h*h*h) + ((h+h + -PE.one)*((PE.one*h*h*h*h*h)+((-(PE.one+PE.one))*h*h)+((-PE.one)*h)+((-PE.one))))) = true from by decide +kernel)
  rwa [c109_half_double,add_neg_cancel,zero_mul,add_zero] at hh

private theorem fiveStep : ((H+(H*H*H))*(H+(H*H*H))+(H+(H*H*H))*(H+(H*H*H)) + -𝟙) = -((H*H*H)+(H*H*H*H)+(H*H*H*H*H)) := by
  let h := PE.var TreeN.zero
  have hh : ((H+(H*H*H))*(H+(H*H*H))+(H+(H*H*H))*(H+(H*H*H)) + -𝟙) = -((H*H*H)+(H*H*H*H)+(H*H*H*H*H)) + ((H+H + -𝟙)*((𝟙*H*H*H*H*H)+(𝟙*H*H*H*H)+((𝟙+(𝟙+𝟙))*H*H*H)+((𝟙+𝟙)*H*H)+((𝟙+𝟙)*H)+(𝟙))) :=
    polyCheck_sound (lookup [H,R]) (show polyCheck
      ((h+(h*h*h))*(h+(h*h*h))+(h+(h*h*h))*(h+(h*h*h)) + -PE.one)
      (-((h*h*h)+(h*h*h*h)+(h*h*h*h*h)) + ((h+h + -PE.one)*((PE.one*h*h*h*h*h)+(PE.one*h*h*h*h)+((PE.one+(PE.one+PE.one))*h*h*h)+((PE.one+PE.one)*h*h)+((PE.one+PE.one)*h)+(PE.one)))) = true from by decide +kernel)
  rwa [c109_half_double,add_neg_cancel,zero_mul,add_zero] at hh

private theorem rootStep : ((𝟙+𝟙+𝟙)*(𝟙+𝟙+𝟙) + -(𝟙+𝟙)) = (𝟙+𝟙+H+(H*H*H))*(𝟙+𝟙+H+(H*H*H))+((H*H*H*H)+(H*H*H*H*H)+(H*H*H*H*H)*H) := by
  let h := PE.var TreeN.zero
  have hh : ((𝟙+𝟙+𝟙)*(𝟙+𝟙+𝟙) + -(𝟙+𝟙)) = (𝟙+𝟙+H+(H*H*H))*(𝟙+𝟙+H+(H*H*H))+((H*H*H*H)+(H*H*H*H*H)+(H*H*H*H*H)*H) + ((H+H + -𝟙)*(((-𝟙)*H*H*H*H*H)+((-𝟙)*H*H*H*H)+((-(𝟙+𝟙))*H*H*H)+((-(𝟙+(𝟙+𝟙)))*H*H)+((-(𝟙+𝟙))*H)+((-(𝟙+(𝟙+𝟙)))))) :=
    polyCheck_sound (lookup [H,R]) (show polyCheck
      ((PE.one+PE.one+PE.one)*(PE.one+PE.one+PE.one) + -(PE.one+PE.one))
      ((PE.one+PE.one+h+(h*h*h))*(PE.one+PE.one+h+(h*h*h))+((h*h*h*h)+(h*h*h*h*h)+(h*h*h*h*h)*h) + ((h+h + -PE.one)*(((-PE.one)*h*h*h*h*h)+((-PE.one)*h*h*h*h)+((-(PE.one+PE.one))*h*h*h)+((-(PE.one+(PE.one+PE.one)))*h*h)+((-(PE.one+PE.one))*h)+((-(PE.one+(PE.one+PE.one))))))) = true from by decide +kernel)
  rwa [c109_half_double,add_neg_cancel,zero_mul,add_zero] at hh

private theorem bStep : ((-(H+H*H)+H*R)*(-(H+H*H)+H*R)+(-(H+H*H)+H*R)*(-(H+H*H)+H*R) + -𝟙) = (-(H*H) + -((H*H*H*H)+(𝟙+H)*(R + -(𝟙+𝟙+H+(H*H*H))))) := by
  let h := PE.var TreeN.zero
  let t := PE.var TreeN.one
  have hh : ((-(H+H*H)+H*R)*(-(H+H*H)+H*R)+(-(H+H*H)+H*R)*(-(H+H*H)+H*R) + -𝟙) = (-(H*H) + -((H*H*H*H)+(𝟙+H)*(R + -(𝟙+𝟙+H+(H*H*H))))) + ((H+H + -𝟙)*((𝟙*H*H*H)+((-(𝟙+𝟙))*H*H*R)+((𝟙+𝟙)*H*H)+((-(𝟙+(𝟙+𝟙)))*H*R)+((((𝟙+𝟙)+(𝟙+𝟙))+((𝟙+𝟙)+(𝟙+(𝟙+𝟙))))*H)+((-𝟙)*R)+((𝟙+(𝟙+𝟙))))+(R*R + -((𝟙+𝟙+𝟙)*(𝟙+𝟙+𝟙) + -(𝟙+𝟙)))*(((𝟙+𝟙)*H*H))) :=
    polyCheck_sound (lookup [H,R]) (show polyCheck
      ((-(h+h*h)+h*t)*(-(h+h*h)+h*t)+(-(h+h*h)+h*t)*(-(h+h*h)+h*t) + -PE.one)
      ((-(h*h) + -((h*h*h*h)+(PE.one+h)*(t + -(PE.one+PE.one+h+(h*h*h))))) + ((h+h + -PE.one)*((PE.one*h*h*h)+((-(PE.one+PE.one))*h*h*t)+((PE.one+PE.one)*h*h)+((-(PE.one+(PE.one+PE.one)))*h*t)+((((PE.one+PE.one)+(PE.one+PE.one))+((PE.one+PE.one)+(PE.one+(PE.one+PE.one))))*h)+((-PE.one)*t)+((PE.one+(PE.one+PE.one))))+(t*t + -((PE.one+PE.one+PE.one)*(PE.one+PE.one+PE.one) + -(PE.one+PE.one)))*(((PE.one+PE.one)*h*h)))) = true from by decide +kernel)
  rwa [c109_half_double,add_neg_cancel,zero_mul,root,add_neg_cancel,zero_mul,add_zero,add_zero] at hh

local notation "E" => (H*H*H)
local notation "V" => (H*H*H*H*H)
local notation "p" => qconst threeQuarterQ
local notation "q" => qconst quarterQ
local notation "d" => qneg (T (T p))
local notation "v" => qneg (T q)
local notation "f" => qconst (halfQ + halfQ*halfQ*halfQ)

private theorem ep : 𝟘 < E := TreeR.mul_pos (TreeR.mul_pos c109_half_pos c109_half_pos) c109_half_pos
private theorem hp : 𝟘 < H*H*H*H := TreeR.mul_pos ep c109_half_pos
private theorem vp : 𝟘 < V := TreeR.mul_pos hp c109_half_pos

private theorem eqQ : eval q = H*H := by
  rw [eval_const,← halfR_agree,← ofQ_mul]
  have h : halfQ*halfQ = quarterQ := by
    calc
      _ = halfQ*(quarterQ+quarterQ) := by rw [quarter_double]
      _ = _ := by rw [left_distrib,← right_distrib,half_double,one_mul]
  rw [h]

private theorem eqP : eval p = H + H*H := by
  rw [← eqQ,eval_const,eval_const,threeQuarterQ,ofQ_add,halfR_agree,add_comm]
private theorem eqD : eval d = 𝟙 + -V := by
  rw [eval_neg,eval_T,eval_T,eqP,pStep,eStep,neg_neg]
private theorem eqV : eval v = 𝟙 + -E := by
  rw [eval_neg,eval_T,eqQ,qStep,neg_neg]

private theorem beta_cut : eval (T betaArg) ≤ eval (qneg q) := by
  have hh : 𝟙+𝟙+H+E ≤ R := by
    apply r67C_le_of_sq_le _ _ (TreeR.le_of_lt r162SqrtSevenReal_pos)
    rw [root,rootStep]
    have hb := CNNA.Elastic.sum_pos (CNNA.Elastic.sum_pos hp vp) (TreeR.mul_pos vp c109_half_pos)
    exact TreeR.le_of_lt (above hb)
  have he := TreeR.add_le_add_right (-(𝟙+𝟙+H+E)) hh
  rw [add_neg_cancel] at he
  have hv := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt
    (CNNA.Elastic.sum_pos TreeR.zero_lt_one c109_half_pos)) he
  rw [mul_zero] at hv
  have ht := TreeR.add_le_add (TreeR.le_of_lt hp) hv
  rw [zero_add] at ht
  have hu := TreeR.add_le_add_left (-(H*H)) (TreeR.neg_le_neg ht)
  rw [neg_zero,add_zero] at hu
  have hq : ofQ threeQuarterQ = H+H*H := by rw [← eval_const,eqP]
  rw [eval_neg,eqQ,eval_T,beta_value,hq,bStep]
  exact hu

private theorem twoA (x : Quad) (h : 𝟘 < eval x) :
    A x + A x = A (T x) := by
  rw [positive x (TreeR.le_of_lt h),half_split]

private theorem lt_half {x : Quad} (h : 𝟘 < eval x) : A x < H := by
  have ha := TreeR.add_lt_add_right (-(𝟙:F)) (CNNA.Elastic.sum_pos (TreeR.mul_pos h h)
    (TreeR.mul_pos h h))
  rw [zero_add,← eval_T] at ha
  have t := TreeR.mul_lt_mul_of_pos_left c109_half_pos (cosine.lt _ ha)
  rw [mul_one] at t
  rw [positive _ (TreeR.le_of_lt h)]
  exact t

private theorem pPos : 𝟘 < eval p := by
  rw [eval_const,← ofQ_zero]
  exact TreeR.ofQ_lt_ofQ threeQuarter_pos

private theorem qPos : 𝟘 < eval q := by
  rw [eval_const,← ofQ_zero]
  exact TreeR.ofQ_lt_ofQ quarter_pos

private theorem tpPos : 𝟘 < eval (T p) := by
  rw [eval_T,eqP,pStep]
  exact ep

private theorem small : phi < H*H := by
  rw [phi,positive _ (TreeR.le_of_lt pPos)]
  exact TreeR.mul_lt_mul_of_pos_left c109_half_pos (lt_half tpPos)

private theorem dsmall : A d ≤ H*phi := by
  have vm : V < 𝟙 := by
    have hm := half_smaller hp
    rw [mul_comm] at hm
    have hf := half_smaller ep
    rw [mul_comm] at hf
    have ht := half_smaller (TreeR.mul_pos c109_half_pos c109_half_pos)
    rw [mul_comm H (H*H)] at ht
    have hu := half_smaller (TreeR.zero_lt_one (K:=QStar))
    rw [mul_one] at hu
    exact TreeR.lt_trans hm (TreeR.lt_trans hf (TreeR.lt_trans ht
      (TreeR.lt_trans (half_smaller c109_half_pos) hu)))
  have ht : 𝟘 < eval d := by rw [eqD]; exact gap_pos vm
  rw [positive _ (TreeR.le_of_lt ht),phi]
  apply TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
  apply cosine.anti
  rw [eval_T,eqP,eqD,dStep]
  exact TreeR.le_of_lt (above (CNNA.Elastic.sum_pos ep
    (CNNA.Elastic.sum_pos (TreeR.mul_pos vp vp) (TreeR.mul_pos vp vp))))

private theorem vlarge : H*(H*H) ≤ A v := by
  have he : 𝟘 < eval v := by
    rw [eqV]
    have ht := half_smaller (TreeR.mul_pos c109_half_pos c109_half_pos)
    rw [mul_comm H (H*H)] at ht
    have hu := half_smaller (TreeR.zero_lt_one (K:=QStar))
    rw [mul_one] at hu
    exact gap_pos (TreeR.lt_trans ht (TreeR.lt_trans (half_smaller c109_half_pos) hu))
  rw [positive _ (TreeR.le_of_lt he)]
  apply TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
  have hf : eval f = H+E := by rw [eval_const,ofQ_add,ofQ_mul,ofQ_mul,halfR_agree]
  apply TreeR.le_trans (y:=A f)
  · rw [positive f (TreeR.le_of_lt (by rw [hf]; exact CNNA.Elastic.sum_pos c109_half_pos ep))]
    apply TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
    have hz : eval (qconst 𝟘) = 𝟘 := by rw [eval_const,ofQ_zero]
    rw [← at_zero _ hz]
    apply cosine.anti
    rw [hz,eval_T,hf,fiveStep]
    have h := TreeR.neg_le_neg (TreeR.le_of_lt (CNNA.Elastic.sum_pos
      (CNNA.Elastic.sum_pos ep hp) vp))
    rwa [neg_zero] at h
  · apply cosine.anti
    rw [hf,eval_T,eqV,vStep]
    have ht := half_smaller hp
    have hu := half_smaller ep
    rw [mul_comm] at ht hu
    exact TreeR.add_le_add_left _ (TreeR.le_of_lt (TreeR.lt_trans ht hu))

private theorem drop_double {x y : F} (h : x+x < y+y) : x < y := by
  have ht := TreeR.mul_lt_mul_of_pos_left c109_half_pos h
  rwa [half_cancel,half_cancel] at ht

private theorem anti_lt {x y : F} (h : x < y) : -y < -x := by
  have ht := TreeR.add_lt_add_right (-x + -y) h
  rwa [← add_assoc,add_neg_cancel,zero_add,add_left_comm,add_neg_cancel,add_zero] at ht

private theorem four : A d = 𝟙 + -((phi+phi)+(phi+phi)) := by
  rw [phi,CNNA.PaperEAngle.opposite,twoA _ pPos,twoA _ tpPos]

private theorem beta_lower : A q < phi+phi := by
  have ht := TreeR.lt_of_le_of_lt dsmall (TreeR.mul_lt_mul_of_pos_left c109_half_pos small)
  have he := TreeR.lt_of_lt_of_le ht vlarge
  rw [four,CNNA.PaperEAngle.opposite,← twoA _ qPos,add_comm 𝟙,add_comm 𝟙] at he
  have hh := anti_lt (rem_lt he)
  rw [neg_neg,neg_neg] at hh
  exact drop_double hh

theorem phi_beta_lower : H < phi+beta := by
  have hb : 𝟘 < eval betaArg := by
    have hc := TreeR.ofQ_lt_ofQ quarter_pos
    rw [ofQ_zero] at hc
    rw [beta_value,← ofQ_neg]
    exact TreeR.lt_trans hc low_lower
  have ha := cosine.anti _ _ beta_cut
  rw [CNNA.PaperEAngle.opposite,← twoA _ hb] at ha
  have hv := TreeR.add_lt_add_right (𝟙 + -A q) beta_lower
  rw [add_left_comm,add_neg_cancel,add_zero] at hv
  have hy := TreeR.add_le_add_right (phi+phi) ha
  rw [add_comm (𝟙 + -A q)] at hy
  apply drop_double
  rw [c109_half_double,add_add_add_comm,add_comm (phi+phi)]
  exact TreeR.lt_of_lt_of_le hv hy

theorem six_phi : 𝟙 < phi+phi+phi+phi+phi+phi := by
  have hp0 : 𝟘 < phi := by
    rw [phi,← phi_eq]
    exact d_pos TreeN.zero
  have ht := TreeR.lt_of_le_of_lt dsmall (TreeR.lt_trans (half_smaller hp0) (above hp0))
  rw [four] at ht
  have h := TreeR.add_lt_add_right ((phi+phi)+(phi+phi)) ht
  rw [restore] at h
  rwa [← add_assoc,← add_assoc,← add_assoc] at h

theorem below_quarter : C1 < H*H := by
  have hh := TreeR.add_lt_add_right 𝟙 (anti_lt phi_beta_lower)
  have e : -H+𝟙 = H := by rw [← c109_half_double,← add_assoc,neg_add_cancel,zero_add]
  rw [e,neg_add,add_comm _ 𝟙,← add_assoc] at hh
  exact TreeR.mul_lt_mul_of_pos_left c109_half_pos hh

theorem above_quarter : H*H < C2 := by
  have h := TreeR.add_lt_add_right (phi+beta) six_phi
  have g := TreeR.add_lt_add_right 𝟙 phi_beta_lower
  rw [add_comm (phi+beta)] at g
  have ht := TreeR.add_lt_add_right (-(𝟙:F)) (TreeR.lt_trans g h)
  rw [add_assoc H,add_neg_cancel,add_zero,← add_assoc _ phi beta,times_seven] at ht
  exact TreeR.mul_lt_mul_of_pos_left c109_half_pos ht

theorem independent_separation : C1 < ofQ quarterQ ∧ ofQ quarterQ < C2 := by
  rw [← eval_const,eqQ]
  exact ⟨below_quarter,above_quarter⟩

end CNNA.PaperELag
