import BreachRatios
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open LocalStar.Rootless.PortBridge CNNA.PaperEPrototype CNNA.PaperEActivation
open CNNA.PaperEWindow
namespace CNNA.PaperEExact.Four.B
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "k" => (s TreeN.two)
def raw : TreeN → Pair
  | [] => (nil,nil)
  | _::n => scale sixteen (sjoin (raw n) (input (machine n).z true))

local notation "j" => TreeN.two
local notation "u" => TreeN.one
local notation "D" => (𝟙+𝟙:F)
def d (n : TreeN) := den (machine n).z
def e (n : TreeN) := sjoin (scale H337 (raw n)) (scale L81 (input (machine n).z true))
def z₂ := scale two (sub (d j) (raw j))
def z₃ := scale two (sub (prod two (d k)) (raw k))
def y₃ := timesP z₃ (scale (opp unit) (sub (prod two (d k)) z₃))
def yD := prod (d k) (d k)
private theorem h₁ : less (prod H337 (d u)) (e u) = true := by decide +kernel
private theorem h₂ : more (d j) (scale two z₂) = true := by decide +kernel
private theorem h₃ : less (d j) z₂ = true := by decide +kernel
private theorem h₄ : less (prod two (prod H337 (d j))) (e j) = true := by decide +kernel
private theorem h₅ : more nil z₃ = true := by decide +kernel
private theorem h₆ : less (d k) (scale two z₃) = true := by decide +kernel
private theorem h₇ : more yD (scale four y₃) = true := by decide +kernel
private theorem h₈ : less (prod three (d (s k))) (raw (s k)) = true := by decide +kernel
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
    real (raw n) = ofQ (val (den (machine n).z)) * acc true ideal n := by
    induction n with
    | nil =>
        change real (nil,nil) = _*(𝟘:F)
        simp only [real,eval,nil_ok,ofQ_zero,zero_mul,zero_add,mul_zero]
    | cons h n ih =>
        cases h
        have hd (z : Rotor) : val (den (turn z)) = val sixteen * val (den z) := by
            simp only [turn,den,sixteen,prod_ok]
            rw [mul_mul_mul_comm (val four) (val z.h),mul_left_comm]
        change real (scale sixteen (sjoin (raw n) (input (machine n).z true))) =
            ofQ (val (den (turn (machine n).z))) * (acc true ideal n + deposit true (CNNA.PaperEPrototype.turn ideal n))
        rw [scale_ok,sjoin_ok,ih,input_ok (machine_valid n).1,calibrated_deposit,hd,ofQ_mul,← left_distrib,mul_assoc]

private theorem dp (n : TreeN) : (𝟘:F) < ofQ (val (d n)) := by
    have h := ofQ_lt_ofQ (den_pos (machine_valid n).1)
    rw [ofQ_zero] at h
    exact h
private theorem ep (n : TreeN) : (𝟘:F) < ofQ (val (prod H337 (d n))) := by
    have h := ofQ_lt_ofQ (TOField.mul_pos H_pos (den_pos (machine_valid n).1))
    rw [ofQ_zero] at h
    rw [prod_ok]
    exact h
private theorem e_ok (n : TreeN) : real (e n) =
    ofQ (val (prod H337 (d n))) * earlyInput ideal true n := by
    rw [e,sjoin_ok,scale_ok,scale_ok,raw_ok,input_ok (machine_valid n).1,← calibrated_deposit,
        prod_ok,ofQ_mul,earlyInput,left_distrib,mul_assoc (ofQ (val H337)) _ (acc true ideal n),
        mul_mul_mul_comm (ofQ (val H337)) _ (ofQ earlyQ),← ofQ_mul,ratio_ok]
    rfl

theorem before₁ : earlyInput ideal true u < 𝟙 := by
    have h := less_ok h₁
    rw [e_ok] at h
    apply clear (ep u)
    rw [mul_one]
    exact h

theorem before₂ : earlyInput ideal true j < D := by
    have h := less_ok h₄
    rw [e_ok,prod_ok two,two_ok,ofQ_mul,ofQ_add,ofQ_one,mul_comm D] at h
    exact clear (ep j) h

def cp := D*(acc true ideal j + -𝟙)
def cq := D*(acc true ideal k + -D)
private theorem z₂_ok : real z₂ = ofQ (val (d j)) * cp := by
    rw [z₂,scale_ok,sub_ok,raw_ok,two_ok,ofQ_add,ofQ_one,cp,mul_left_comm (ofQ (val (d j))) D,
        left_distrib (ofQ (val (d j))),mul_neg,mul_one]
    rfl
private theorem z₃_ok : real z₃ = ofQ (val (d k)) * cq := by
    rw [z₃,scale_ok,sub_ok,raw_ok,prod_ok,ofQ_mul,two_ok,ofQ_add,ofQ_one,cq,
        mul_left_comm (ofQ (val (d k))) D,left_distrib (ofQ (val (d k))),mul_neg,
        mul_comm D (ofQ (val (d k)))]
    rfl

theorem first_range : 𝟙 < D*cp ∧ cp < 𝟙 := by
    have h := more_ok h₂
    have l := less_ok h₃
    rw [scale_ok,z₂_ok,two_ok,ofQ_add,ofQ_one,mul_left_comm] at h
    rw [z₂_ok] at l
    constructor
    · apply clear (dp j)
      rw [mul_one]; exact h
    · apply clear (dp j)
      rw [mul_one]; exact l

theorem second_range : 𝟘 < cq ∧ D*cq < 𝟙 := by
    have h := more_ok h₅
    have l := less_ok h₆
    rw [z₃_ok,nil_ok,ofQ_zero] at h
    rw [scale_ok,z₃_ok,two_ok,ofQ_add,ofQ_one,mul_left_comm] at l
    constructor
    · apply clear (dp k)
      rw [mul_zero]; exact h
    · apply clear (dp k)
      rw [mul_one]; exact l

theorem second_light : 𝟙 < D*(D*yield cq) := by
    have hc : cq < 𝟙 := by
        apply clear d_pos
        rw [mul_one]
        have h := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
        rw [zero_add] at h
        exact TreeR.lt_trans second_range.2 h
    have hr : response cq = cq :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (TreeR.le_of_lt second_range.1) (TreeR.le_of_lt hc)
    have hy : real y₃ = ofQ (val yD) * yield cq := by
        rw [y₃,timesP_ok,scale_ok,sub_ok,z₃_ok,opp_ok,unit_ok,ofQ_neg,ofQ_one,
            neg_mul,one_mul,neg_add,neg_neg,prod_ok,two_ok,ofQ_mul,ofQ_add,ofQ_one,
            yD,prod_ok,ofQ_mul,yield,hr,mul_mul_mul_comm _ _ cq,
            left_distrib (ofQ (val (d k))) D,mul_neg,add_comm (-(ofQ (val (d k))*cq)),mul_comm D]
    have h := more_ok h₇
    rw [scale_ok,hy,four_ok,ofQ_add,ofQ_add,ofQ_one,mul_left_comm] at h
    have hp : (𝟘:F) < ofQ (val yD) := by
        rw [yD,prod_ok,ofQ_mul]
        exact TreeR.mul_pos (dp k) (dp k)
    apply clear hp
    rw [mul_one,← mul_assoc D,right_distrib (𝟙:F) 𝟙 D,one_mul]
    exact h

theorem final_bound : acc true ideal (s k) < D+𝟙 := by
    have h := less_ok h₈
    rw [raw_ok,prod_ok,three_ok,ofQ_mul,ofQ_add,ofQ_add,ofQ_one,mul_comm (D+𝟙)] at h
    exact clear (dp (s k)) h
end CNNA.PaperEExact.Four.B
