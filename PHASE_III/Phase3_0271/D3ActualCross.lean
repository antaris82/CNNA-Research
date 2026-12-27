import Phase3_0271.D3CrossExist
import Phase3_0271.D3ActualCode
import Phase3_0271.D3ActualCrossBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAlgorithm CNNA.PaperETemporal
open CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.DoseProfile
open CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.CrossExist
open CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.ActualCrossBounds
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.ActualCross

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def parity (i : Bool) : Q := if i then 𝟙 else 𝟘
def earlyCenter (i : Bool) : Q := halfQ*(parity i+earlyQ)
def earlyLevel (i : Bool) : Q := parity i
def earlyGap (i : Bool) : Quad := (earlyLevel i + -earlyCenter i,offset i)

private theorem early_value_false : eval (earlyGap false) = A0 + -(c109Half*ofQ earlyQ) := by
  unfold earlyGap earlyLevel earlyCenter parity eval
  dsimp only
  rw [ite_eq_right (by decide : ¬ false = true),zero_add,zero_add,ofQ_neg,ofQ_mul,halfR_agree,add_comm]
  rfl

private theorem early_value_true : eval (earlyGap true) = c109Half*ofQ lateQ + -A0 := by
  have e : (𝟙:Q) + -(halfQ*(𝟙+earlyQ)) = halfQ*lateQ := by
    have hhalf : (𝟙:Q)+ -halfQ = halfQ := by
      calc
        (𝟙:Q)+ -halfQ = (halfQ+halfQ)+ -halfQ := congrArg (fun a : Q => a+ -halfQ) half_double.symm
        _ = halfQ := by rw [add_assoc,add_neg_cancel,add_zero]
    have hh : (𝟙:Q)+ -earlyQ = lateQ := by
      calc
        (𝟙:Q)+ -earlyQ = (earlyQ+lateQ)+ -earlyQ := congrArg (fun a : Q => a+ -earlyQ) splitQ.symm
        _ = lateQ := by rw [add_right_comm,add_neg_cancel,zero_add]
    calc
      (𝟙:Q) + -(halfQ*(𝟙+earlyQ)) = (𝟙+ -halfQ) + -(halfQ*earlyQ) := by
        rw [left_distrib,mul_one,neg_add,add_assoc]
      _ = halfQ*(𝟙+ -earlyQ) := by rw [hhalf,left_distrib,mul_one,mul_neg]
      _ = halfQ*lateQ := by rw [hh]
  unfold earlyGap earlyLevel earlyCenter parity eval
  dsimp only
  rw [ite_eq_left (rfl : true = true),e,ofQ_mul,halfR_agree]
  change c109Half*ofQ lateQ+cA true = _
  rw [signA]

theorem early_gap_strict (i : Bool) :
    eval (product (earlyGap i) (earlyGap i)) < eval (qconst (radiusSquared earlyQ)) := by
  rw [product_eval,eval_const,← coeff_radius i earlyQ]
  have hb := c109_mul_self_nonneg (cB i earlyQ)
  have h := TreeR.add_le_add_left (cA i*cA i) hb
  rw [add_zero] at h
  cases i
  · rw [early_value_false]
    exact TreeR.lt_of_lt_of_le earlyA_inside h
  · rw [early_value_true]
    have eq : cA true*cA true = A0*A0 := by
      rw [signA,neg_mul_neg]
    rw [eq] at h ⊢
    exact TreeR.lt_of_lt_of_le earlyB_inside h

theorem early_crossing (i : Bool) : ∃ x y : F, x*x+y*y = 𝟙 ∧
    center i (earlyCenter i) + signal i earlyQ x y = ofQ (earlyLevel i) ∧
    𝟘 < slope i earlyQ x y := by
  have h := early_gap_strict i
  rw [product_eval,eval_const,← coeff_radius i earlyQ] at h
  have hp := TreeR.lt_of_le_of_lt (c109_mul_self_nonneg (eval (earlyGap i))) h
  obtain ⟨x,y,hn,hv,hs⟩ := circle_cross_exists (cA i) (cB i earlyQ) (eval (earlyGap i)) h hp
  refine ⟨x,y,hn,?_,hs⟩
  unfold signal center
  rw [hv,earlyGap,eval,ofQ_add,ofQ_neg,cA]
  let A := PE.var o
  let B := PE.var (s o)
  let T := PE.var (s (s o))
  exact polyCheck_sound (lookup [ofQ (earlyCenter i),ofQ (offset i)*r162SqrtSevenReal,ofQ (earlyLevel i)]) (show polyCheck
    (A+ -B+(T+ -A+B)) T = true from by decide +kernel)

end CNNA.PaperEWaiting.ActualCross
