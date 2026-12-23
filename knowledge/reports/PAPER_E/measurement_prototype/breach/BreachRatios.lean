import BreachBits
import H11Algebra
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open LocalStar.Rootless.PortBridge CNNA.PaperEPrototype CNNA.PaperEActivation
open CNNA.PaperEWindow
namespace CNNA.PaperEExact.Four
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "k" => (s TreeN.two)
local notation "D" => (𝟙+𝟙:F)

def eWeight := earlyInput ideal false k
def lWeight := acc false ideal (s k)
def eControl := D * (eWeight + -𝟙)
def eLamp := yield eControl
def lControl := D * (lWeight + -(eLamp + 𝟙))

theorem gain_ok : kappa two * price = D := by rw [kappa_ok,two_ok,ofQ_add,ofQ_one]

theorem d_pos : (𝟘:F) < D := by
    have h := TreeR.ofQ_lt_ofQ two_pos
    rwa [ofQ_zero,two_ok,ofQ_add,ofQ_one] at h

theorem clear {d x y : F} (hd : 𝟘 < d) (h : d*x < d*y) : x < y := by
    have h₀ := TreeR.add_lt_add_right (-(d*x)) h
    rw [add_neg_cancel,← mul_neg,← left_distrib] at h₀
    have h₁ := TreeR.add_lt_add_right x (c109_pos_of_mul_pos hd (by rw [mul_comm];exact h₀))
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h₁

private theorem more_ok {a : Pair} {d : Signed} (h : more d a = true) :
    ofQ (val d) < real a := by
    have e := (check_ok _ _).mp h
    rw [inc_ok,unit_ok,ofQ_add,ofQ_one] at e
    have t := TreeR.add_lt_add_right (ofQ (val d)) TreeR.zero_lt_one
    rw [zero_add,add_comm] at t
    exact TreeR.lt_of_lt_of_le t e

private theorem less_ok {a : Pair} {d : Signed} (h : less d a = true) :
    real a < ofQ (val d) := by
    have e := more_ok (a := scale (opp unit) a) (d := opp d) h
    rw [scale_ok,opp_ok,opp_ok,unit_ok,ofQ_neg,ofQ_neg,ofQ_one,neg_mul,one_mul] at e
    have t := TreeR.add_lt_add_right (real a) e
    rw [neg_add_cancel] at t
    have v := TreeR.add_lt_add_right (ofQ (val d)) t
    rwa [add_right_comm,neg_add_cancel,zero_add,zero_add] at v

private theorem timesP_ok (a b : Pair) : real (timesP a b) = real a * real b := by
    simp only [real,timesP,inc_ok,prod_ok,seven_ok]
    exact CNNA.PaperEAlgorithm.product_eval (val a.1,val a.2) (val b.1,val b.2)

private theorem raw_ok (n : TreeN) :
    real (raw n) = ofQ (val (den (machine n).z)) * acc false ideal n := by
    induction n with
    | nil =>
        change real (nil,nil) = _*(𝟘:F)
        simp only [real,eval,nil_ok,ofQ_zero,zero_mul,zero_add,mul_zero]
    | cons h n ih =>
        cases h
        have hd (z : Rotor) : val (den (turn z)) = val sixteen * val (den z) := by
            simp only [turn,den,sixteen,prod_ok]
            rw [mul_mul_mul_comm (val four) (val z.h),mul_left_comm]
        change real (scale sixteen (sjoin (raw n) (input (machine n).z false))) =
            ofQ (val (den (turn (machine n).z))) * (acc false ideal n + deposit false (CNNA.PaperEPrototype.turn ideal n))
        rw [scale_ok,sjoin_ok,ih,input_ok (machine_valid n).1,calibrated_deposit,hd,ofQ_mul,← left_distrib,mul_assoc]

private theorem den_l : (𝟘:F) < ofQ (val cl) := by
    have h := ofQ_lt_ofQ (den_pos (machine_valid k).1)
    rwa [ofQ_zero] at h

private theorem den_e : (𝟘:F) < ofQ (val ce) := by
    have h := ofQ_lt_ofQ (TOField.mul_pos H_pos (den_pos (machine_valid k).1))
    rw [ofQ_zero] at h
    rw [ce,prod_ok]
    exact h

theorem prior_bound : acc false ideal k < 𝟙 := by
    have h := less_ok prior
    rw [r,raw_ok] at h
    apply clear den_l
    rwa [mul_one]

private theorem pl_ok : real pl = ofQ (val cl) * lWeight := by
    rw [pl,sjoin_ok,r,raw_ok,m,input_ok (machine_valid k).1,← calibrated_deposit,← left_distrib]
    rfl

private theorem pe_ok : real pe = ofQ (val ce) * eWeight := by
    rw [pe,sjoin_ok,scale_ok,scale_ok,r,raw_ok,m,input_ok (machine_valid k).1,← calibrated_deposit,
        ce,prod_ok,ofQ_mul,eWeight,earlyInput,left_distrib,mul_assoc (ofQ (val H337)) _ (acc false ideal k),
        mul_mul_mul_comm (ofQ (val H337)) _ (ofQ earlyQ),← ofQ_mul,ratio_ok]
    rfl

private theorem ue_ok : real ue = ofQ (val ce) * eControl := by
    rw [ue,scale_ok,sub_ok,pe_ok,two_ok,ofQ_add,ofQ_one,eControl,mul_left_comm (ofQ (val ce)) D,
        left_distrib (ofQ (val ce)),mul_neg,mul_one]

theorem e_range : 𝟘 < eControl ∧ eControl < 𝟙 := by
    have h := more_ok early_lower
    have l := less_ok early_upper
    rw [ue_ok,nil_ok,ofQ_zero] at h
    rw [ue_ok] at l
    constructor
    · apply clear den_e
      rw [mul_zero]; exact h
    · apply clear den_e
      rw [mul_one]; exact l

private theorem ye_ok : real ye = ofQ (val dy) * eLamp := by
    have h : response eControl = eControl :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (TreeR.le_of_lt e_range.1) (TreeR.le_of_lt e_range.2)
    rw [ye,timesP_ok,scale_ok,sub_ok,ue_ok,opp_ok,unit_ok,ofQ_neg,ofQ_one,
        neg_mul,one_mul,neg_add,neg_neg,prod_ok,two_ok,ofQ_mul,ofQ_add,ofQ_one,
        dy,prod_ok,ofQ_mul,eLamp,yield,h,mul_mul_mul_comm _ _ eControl,
        left_distrib (ofQ (val ce)) D,mul_neg,add_comm (-(ofQ (val ce)*eControl)),mul_comm D]

private theorem den_y : (𝟘:F) < ofQ (val dy) := by
    rw [dy,prod_ok,ofQ_mul]
    exact TreeR.mul_pos den_e den_e

theorem y_range : 𝟙 < (D*D)*eLamp ∧ D*eLamp < 𝟙 := by
    have h := more_ok early_lamp_lo
    have l := less_ok early_lamp_hi
    rw [scale_ok,ye_ok,four_ok,ofQ_add,ofQ_add,ofQ_one,mul_left_comm] at h
    rw [scale_ok,ye_ok,two_ok,ofQ_add,ofQ_one,mul_left_comm] at l
    constructor
    · apply clear den_y
      rw [mul_one,right_distrib (𝟙:F) 𝟙 D,one_mul]
      exact h
    · apply clear den_y
      rwa [mul_one]

private theorem ul_ok : real ul = ofQ (val dl) * lControl := by
    rw [ul,scale_ok,sjoin_ok,scale_ok,sub_ok,pl_ok,scale_ok,opp_ok,ofQ_neg,ye_ok,two_ok,ofQ_add,ofQ_one,
        dl,prod_ok,ofQ_mul,lControl,mul_left_comm (ofQ (val cl)*ofQ (val dy)) D,
        add_comm eLamp,neg_add,← add_assoc lWeight,left_distrib _ (lWeight+ -𝟙),
        mul_comm (ofQ (val cl)) (ofQ (val dy)),mul_assoc (ofQ (val dy)),
        left_distrib (ofQ (val cl)) lWeight,mul_neg,mul_one,neg_mul,
        mul_neg,mul_comm (ofQ (val dy)) (ofQ (val cl)),mul_assoc]

theorem l_range : 𝟙 < D*lControl ∧ lControl < 𝟙 := by
    have h := more_ok late_lower
    have l := less_ok late_upper
    have hp : (𝟘:F) < ofQ (val dl) := by
        rw [dl,prod_ok,ofQ_mul]
        exact TreeR.mul_pos den_l den_y
    rw [scale_ok,ul_ok,two_ok,ofQ_add,ofQ_one,mul_left_comm] at h
    rw [ul_ok] at l
    constructor
    · apply clear hp
      rw [mul_one]; exact h
    · apply clear hp
      rw [mul_one]; exact l

theorem l_bound : lWeight < D := by
    have h := less_ok late_floor
    rw [pl_ok,prod_ok,two_ok,ofQ_mul,ofQ_add,ofQ_one,mul_comm D] at h
    exact clear den_l h

end CNNA.PaperEExact.Four
