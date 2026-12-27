import Phase3_0271.H11Algebra
import Phase3_0267.ContactMargin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEAlgorithm

namespace CNNA.PaperEWaiting.Crossing

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def sevenInv : Q := inv r162SevenQ

def offset (i : Bool) : Q :=
    if i then -(threeQuarterQ*sevenInv) else threeQuarterQ*sevenInv

def radiusSquared (f : Q) : Q := sevenInv + -(quarterQ*(f*(𝟙 + -f)))

private theorem coeff_pos : 𝟘 < threeQuarterQ*sevenInv :=
    TOField.mul_pos threeQuarter_pos (TOField.inv_pos r162SevenQ_pos)

theorem offset_double_ne (i : Bool) : offset i+offset i ≠ 𝟘 := by
    have hp := TOField.lt_trans coeff_pos (TOField.lt_add_of_pos_right coeff_pos)
    cases i
    · rw [offset,ite_eq_right (by decide : ¬ false = true)]
      exact Ne.symm (TOField.ne_of_lt hp)
    · rw [offset,ite_eq_left (rfl : true = true),← neg_add]
      have hn := TOField.neg_lt_neg hp
      rw [neg_zero] at hn
      exact TOField.ne_of_lt hn

theorem half_square : halfQ*halfQ = quarterQ := by
    calc
      halfQ*halfQ = halfQ*(quarterQ+quarterQ) := by rw [quarter_double]
      _ = quarterQ := by rw [left_distrib,← right_distrib,half_double,one_mul]

theorem offset_constant (i : Bool) :
    (offset i*offset i)*r162SevenQ + quarterQ*(halfQ*halfQ) = sevenInv := by
    have hi : sevenInv*r162SevenQ = 𝟙 := inv_mul_cancel' (LocalStar.ne_zero_of_pos r162SevenQ_pos)
    have hj : r162SevenQ*sevenInv = 𝟙 := by rw [mul_comm,hi]
    have hn := phase_coeff_norm
    rw [phaseC,neg_mul_neg] at hn
    have h := congrArg (fun z : Q => z*sevenInv) hn
    rw [right_distrib,mul_assoc (quarterQ*quarterQ),hj,mul_one,one_mul] at h
    have hscale : ((threeQuarterQ*sevenInv)*(threeQuarterQ*sevenInv))*r162SevenQ =
        threeQuarterQ*threeQuarterQ*sevenInv := by
      rw [mul_mul_mul_comm, mul_assoc (threeQuarterQ*threeQuarterQ),
        mul_assoc sevenInv,hi,mul_one]
    cases i
    · rw [offset,ite_eq_right (by decide : ¬ false = true),hscale,half_square]
      exact h
    · rw [offset,ite_eq_left (rfl : true = true),neg_mul_neg,hscale,half_square]
      exact h

theorem shifted_square (f : Q) :
    (f + -halfQ)*(f + -halfQ) = halfQ*halfQ + -(f*(𝟙 + -f)) := by
    rw [← half_double]
    let a := PE.var o
    let b := PE.var (s o)
    exact polyCheck_sound (lookup [f,halfQ]) (show polyCheck
      ((a+ -b)*(a+ -b)) (b*b+ -(a*(b+b+ -a))) = true from by decide +kernel)

theorem radius_identity (i : Bool) (f : Q) :
    radiusSquared f = (offset i*offset i)*r162SevenQ +
      quarterQ*((f+ -halfQ)*(f+ -halfQ)) := by
    rw [shifted_square,left_distrib,mul_neg,← add_assoc,offset_constant,radiusSquared]

theorem no_tangent (i : Bool) (d f : Q) (hf : f ≠ halfQ) :
    eval (product (d,offset i) (d,offset i)) ≠ ofQ (radiusSquared f) := by
    intro h
    let a := product (d,offset i) (d,offset i)
    let z := qadd a (qneg (qconst (radiusSquared f)))
    have hz : eval z = 𝟘 := by
      unfold z
      rw [eval_add,eval_neg,eval_const,show eval a = ofQ (radiusSquared f) from h,add_neg_cancel]
    obtain ⟨hr,hi⟩ := eval_injective_zero z.1 z.2 hz
    change d*offset i+offset i*d + -𝟘 = 𝟘 at hi
    rw [neg_zero,add_zero,mul_comm d,← right_distrib] at hi
    have hd : d = 𝟘 := eq_zero_of_mul_eq_zero_left (offset_double_ne i) hi
    change (d*d+(offset i*offset i)*r162SevenQ) + -radiusSquared f = 𝟘 at hr
    rw [hd,zero_mul,zero_add] at hr
    have hrad := eq_of_add_neg_eq_zero hr
    have he := (radius_identity i f).symm.trans hrad.symm
    have hq : quarterQ*((f+ -halfQ)*(f+ -halfQ)) = 𝟘 :=
        add_left_cancel (he.trans (add_zero _).symm)
    have hsq := eq_zero_of_mul_eq_zero_left (Ne.symm (TOField.ne_of_lt quarter_pos)) hq
    have hdiff : f + -halfQ ≠ 𝟘 := fun e => hf (eq_of_add_neg_eq_zero e)
    exact hdiff (eq_zero_of_mul_eq_zero_left hdiff hsq)

private theorem sq_strict {a b : Q} (ha : 𝟘 ≤ a) (hab : a < b) : a*a < b*b := by
    have h1 := TOField.mul_le_mul_of_nonneg_left ha (TOField.le_of_lt hab)
    have h2 := TOField.mul_lt_mul_of_pos_left (TOField.lt_of_le_of_lt ha hab) hab
    rw [mul_comm a b] at h1
    exact TOField.lt_of_le_of_lt h1 h2

theorem early_ne_half : earlyQ ≠ halfQ := by
    intro he
    have hs := splitQ
    rw [he,← half_double] at hs
    have hl := add_left_cancel hs
    let t : Q := 𝟙+𝟙
    let x := t+𝟙
    let y := t+t
    let L := (x*x)*(x*x)
    let M := (y*y)*(y*y)
    have hxy : x < y := by
      have ht : (𝟙:Q) < t := TOField.lt_add_of_pos_right TOField.zero_lt_one
      exact TOField.add_lt_add_left t ht
    have hx : 𝟘 ≤ x :=
      TOField.le_of_lt (TOField.lt_trans TOField.zero_lt_one
        (TOField.lt_trans (TOField.lt_add_of_pos_right TOField.zero_lt_one)
          (TOField.lt_add_of_pos_right TOField.zero_lt_one)))
    have hsq := sq_strict hx hxy
    have hL : L < M := sq_strict (TOField.mul_nonneg hx hx) hsq
    have h := splitQ_exact
    change LocalStar.Rootless.PortBridge.qc*y = -x ∧ (L+M)*earlyQ = L ∧ (L+M)*lateQ = M at h
    rw [he,hl] at h
    exact (TOField.ne_of_lt hL) (h.2.1.symm.trans h.2.2)

theorem early_transverse (i : Bool) (d : Q) :
    eval (product (d,offset i) (d,offset i)) ≠ ofQ (radiusSquared earlyQ) :=
    no_tangent i d earlyQ early_ne_half

theorem final_transverse (i : Bool) (d : Q) :
    eval (product (d,offset i) (d,offset i)) ≠ ofQ (radiusSquared 𝟙) :=
    no_tangent i d 𝟙 (Ne.symm (TOField.ne_of_lt ff_ew_half_facts.2.2))

end CNNA.PaperEWaiting.Crossing
