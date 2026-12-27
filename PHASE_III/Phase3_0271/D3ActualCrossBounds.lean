import Phase3_0271.D3CrossExist
import Phase3_0271.D3ActualCode

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEAlgorithm CNNA.PaperELimit
open CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.Transverse
open CNNA.PaperEWaiting.CrossExist CNNA.PaperEWaiting.ActualCode
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperERegeneration CNNA.PaperELag

namespace CNNA.PaperEWaiting.ActualCrossBounds

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "S" => r162SqrtSevenReal

def A0 : F := cA false

theorem signA : cA true = -A0 := by rw [cA,offset,ite_eq_left rfl,ofQ_neg,neg_mul]; rfl

private theorem A0_pos : 𝟘 < A0 := by
  have h : 𝟘 < (threeQuarterQ * sevenInv : Q) := TOField.mul_pos threeQuarter_pos (TOField.inv_pos r162SevenQ_pos)
  have h' := ofQ_lt_ofQ h
  rw [ofQ_zero] at h'
  exact TreeR.mul_pos h' r162SqrtSevenReal_pos

private theorem sqrt_lt_three : S < ofQ r162ThreeQ := by
  let T : F := ofQ r162ThreeQ
  have ht : 𝟘 < T := by
    unfold T r162ThreeQ
    rw [ofQ_add,ofQ_add,ofQ_one]
    exact TreeR.lt_trans TreeR.zero_lt_one (TreeR.lt_trans (above TreeR.zero_lt_one) (above TreeR.zero_lt_one))
  have hsum : 𝟘 < T+S := TreeR.lt_trans ht (above r162SqrtSevenReal_pos)
  have e : (T+ -S)*(T+S) = (𝟙: F)+𝟙 := by
    let A := PE.var o
    let B := PE.var (s o)
    have he := polyCheck_sound (lookup [T,S]) (show polyCheck
      ((A+ -B)*(A+B)) (A*A+ -(B*B)) = true from by decide +kernel)
    change (T+ -S)*(T+S) = T*T+ -(S*S) at he
    rw [he,r162SqrtSevenReal_square]
    change ofQ r162ThreeQ*ofQ r162ThreeQ + -(ofQ r162SevenQ) = _
    rw [← ofQ_mul,← ofQ_neg,← ofQ_add,r162SevenQ,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add,ofQ_add,ofQ_one]
  have hp : 𝟘 < (T+ -S)*(T+S) := by
    rw [e]
    exact TreeR.lt_trans TreeR.zero_lt_one (above TreeR.zero_lt_one)
  have hd := c109_pos_of_mul_pos hsum hp
  have h := TreeR.add_lt_add_right S hd
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h

private theorem quarter_lt_A0 : ofQ quarterQ < A0 := by
  have hquarter : 𝟘 < ofQ quarterQ := by
    have h := ofQ_lt_ofQ quarter_pos
    rwa [ofQ_zero] at h
  have h := TreeR.mul_lt_mul_of_pos_left hquarter sqrt_lt_three
  have eq : (quarterQ : Q)*r162ThreeQ = threeQuarterQ := by
    unfold r162ThreeQ threeQuarterQ
    rw [left_distrib,left_distrib,mul_one,quarter_double,add_comm]
  rw [← ofQ_mul,eq] at h
  have hs : A0*S = ofQ threeQuarterQ := by
    change ofQ (threeQuarterQ*sevenInv)*S*S = _
    rw [mul_assoc,r162SqrtSevenReal_square,← ofQ_mul,mul_assoc,
      show sevenInv*r162SevenQ=𝟙 from inv_mul_cancel' (LocalStar.ne_zero_of_pos r162SevenQ_pos),mul_one]
  rw [← hs] at h
  have u := TreeR.add_lt_add_right (-(ofQ quarterQ*S)) h
  rw [add_neg_cancel,← neg_mul,← right_distrib] at u
  have k := c109_pos_of_mul_pos r162SqrtSevenReal_pos u
  have t := TreeR.add_lt_add_right (ofQ quarterQ) k
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at t

private theorem half_lt_double : H < A0+A0 := by
  have h := TreeR.add_lt_add_right A0 quarter_lt_A0
  have k := TreeR.add_lt_add_right (ofQ quarterQ) quarter_lt_A0
  rw [add_comm A0 (ofQ quarterQ)] at k
  have h' := TreeR.lt_trans k h
  rw [← ofQ_add,quarter_double,halfR_agree] at h'
  exact h'

private theorem early_half_bounds : 𝟘 < H*ofQ earlyQ ∧ H*ofQ earlyQ < H := by
  have a := ofQ_lt_ofQ splitQ_pos.1
  rw [ofQ_zero] at a
  have b := ofQ_lt_ofQ early_upper
  rw [ofQ_one] at b
  exact ⟨TreeR.mul_pos c109_half_pos a,by simpa only [mul_one] using TreeR.mul_lt_mul_of_pos_left c109_half_pos b⟩

private theorem late_half_bounds : 𝟘 < H*ofQ lateQ ∧ H*ofQ lateQ < H := by
  have a := ofQ_lt_ofQ splitQ_pos.2
  rw [ofQ_zero] at a
  have b : lateQ < 𝟙 := by
    have h := TOField.lt_add_of_pos_right (x:=lateQ) splitQ_pos.1
    rwa [add_comm,splitQ] at h
  have c := ofQ_lt_ofQ b
  rw [ofQ_one] at c
  exact ⟨TreeR.mul_pos c109_half_pos a,by simpa only [mul_one] using TreeR.mul_lt_mul_of_pos_left c109_half_pos c⟩

private theorem square_inside (a b : F) (hb : 𝟘 < b) (h : b < a+a) :
    (a + -b)*(a + -b) < a*a := by
  have hg := TreeR.add_lt_add_right (-b) h
  rw [add_neg_cancel] at hg
  have hp := TreeR.mul_pos hb hg
  let A := PE.var o
  let B := PE.var (s o)
  have e := polyCheck_sound (lookup [a,b]) (show polyCheck
    (B*(A+A+ -B)) (A*A+ -((A+ -B)*(A+ -B))) = true from by decide +kernel)
  change b*(a+a+ -b) = a*a+ -((a+ -b)*(a+ -b)) at e
  rw [e] at hp
  have k := TreeR.add_lt_add_right ((a+ -b)*(a+ -b)) hp
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at k

theorem earlyA_inside : (A0 + -(H*ofQ earlyQ))*(A0 + -(H*ofQ earlyQ)) < A0*A0 :=
  square_inside A0 (H*ofQ earlyQ) early_half_bounds.1 (TreeR.lt_trans early_half_bounds.2 half_lt_double)

theorem earlyB_inside : (H*ofQ lateQ + -A0)*(H*ofQ lateQ + -A0) < A0*A0 := by
  have h := square_inside A0 (H*ofQ lateQ) late_half_bounds.1 (TreeR.lt_trans late_half_bounds.2 half_lt_double)
  have e : H*ofQ lateQ + -A0 = -(A0 + -(H*ofQ lateQ)) := by rw [neg_add,neg_neg,add_comm]
  rw [e,neg_mul_neg]
  exact h

end CNNA.PaperEWaiting.ActualCrossBounds
