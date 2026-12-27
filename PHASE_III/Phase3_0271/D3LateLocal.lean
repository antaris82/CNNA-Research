import Phase3_0271.D3ActualIntervals
import Phase3_0271.D3PhaseParameter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.Transverse
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.CrossIncrement
open CNNA.PaperEWaiting.CrossExist CNNA.PaperEWaiting.ActualIntervals
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.LateLocal

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half

def inward (i : Bool) (y : F) : F := if i then -y else y

def excessProfile (i : Bool) (x y : F) : F := profile i 𝟙 𝟙 x y + -𝟙

theorem excess_form (i : Bool) (x y : F) :
    excessProfile i x y = ofQ quarterQ*inward i y + -(cA i*(𝟙 + -x)) := by
  have e : halfQ*((𝟙:Q)+𝟙)=𝟙 := by rw [left_distrib,mul_one,half_double]
  have h : halfQ*(𝟙:Q)+ -quarterQ=quarterQ := by rw [mul_one,← quarter_double,add_assoc,add_neg_cancel,add_zero]
  unfold excessProfile profile center signal cB
  rw [e,ofQ_one,h]
  let A := PE.var o
  let B := PE.var (s o)
  let X := PE.var (s (s o))
  let Y := PE.var (s (s (s o)))
  let U := PE.one
  cases i
  · exact polyCheck_sound (lookup [cA false,ofQ quarterQ,x,y]) (show polyCheck
      ((U+ -A+(A*X+B*Y))+ -U) (B*Y+ -(A*(U+ -X))) = true from by decide +kernel)
  · simp only [sign,inward]
    exact polyCheck_sound (lookup [cA true,ofQ quarterQ,x,y]) (show polyCheck
      ((U+ -A+(A*X+(-B)*Y))+ -U) (B*(-Y)+ -(A*(U+ -X))) = true from by decide +kernel)

private theorem inv_pos_real (b : F) (hb : 𝟘 < b) : ∃ v : F, b*v=𝟙 ∧ 𝟘 < v := by
  obtain ⟨v,hv⟩ := TreeR.exists_inv_of_apart (Or.inr hb : RApart b 𝟘)
  refine ⟨v,hv,c109_pos_of_mul_pos hb ?_⟩
  rw [mul_comm,hv]
  exact TreeR.zero_lt_one

private theorem late_bounds : 𝟘 < ofQ lateQ ∧ ofQ lateQ < 𝟙 := by
  have hl := ofQ_lt_ofQ splitQ_pos.2
  rw [ofQ_zero] at hl
  have hu := TOField.lt_add_of_pos_right (x:=lateQ) splitQ_pos.1
  rw [add_comm,splitQ] at hu
  have hu' := ofQ_lt_ofQ hu
  rw [ofQ_one] at hu'
  exact ⟨hl,hu'⟩

theorem small_neighborhood (i : Bool) (ε : F) (he : 𝟘 < ε) :
    ∃ r : F, 𝟘 < r ∧ ∀ x y : F,
      𝟘 ≤ x → x ≤ 𝟙 → x*x+y*y=𝟙 → 𝟘 < inward i y → inward i y < r →
      (𝟘 < excessProfile i x y ∧ excessProfile i x y < ε ∧ excessProfile i x y < 𝟙) ∧
      𝟘 < profile i 𝟙 earlyQ x y ∧ profile i 𝟙 earlyQ x y < 𝟙 := by
  let q := ofQ quarterQ
  have hq : 𝟘 < q := by
    have h := ofQ_lt_ofQ quarter_pos
    rwa [ofQ_zero] at h
  obtain ⟨B,r,a,b,hB,hr,ha,hb,hw⟩ := positive_width_exists (L:=cA i) hq
  obtain ⟨c,hc,hce,hc1⟩ := smaller he (TreeR.zero_lt_one (K:=Q))
  obtain ⟨d,hd,hdc,hdl⟩ := smaller hc (TreeR.mul_pos late_bounds.1 c109_half_pos)
  obtain ⟨v,hv,hvp⟩ := inv_pos_real b hb
  obtain ⟨r',hr',hr'r,hr'd⟩ := smaller hr (TreeR.mul_pos hd hvp)
  obtain ⟨r'',hr'',hr''r,hr''1⟩ := smaller hr' (TreeR.zero_lt_one (K:=Q))
  refine ⟨r'',hr'',?_⟩
  intro x y hx hxu hn ht htr
  let t := inward i y
  have hn' : x*x+t*t=𝟙 := by
    cases i
    · exact hn
    · rw [show t = -y from rfl,neg_mul_neg]
      exact hn
  have htr' : t < r' := TreeR.lt_trans htr hr''r
  have htrr := TreeR.lt_trans htr' hr'r
  have htv := TreeR.lt_trans htr' hr'd
  have ht1 : t < 𝟙 := TreeR.lt_trans htr hr''1
  have hbt := TreeR.mul_lt_mul_of_pos_left hb htv
  rw [mul_left_comm b d,hv,mul_one] at hbt
  obtain ⟨hlo,hhi⟩ := hw x t hx hxu hn' (TreeR.le_of_lt ht) (TreeR.le_of_lt htrr)
  rw [← excess_form i x y] at hlo hhi
  have hp := TreeR.lt_of_lt_of_le (TreeR.mul_pos ha ht) hlo
  have hpd := TreeR.lt_of_le_of_lt hhi hbt
  have hpc := TreeR.lt_trans hpd hdc
  have hpe := TreeR.lt_trans hpc hce
  have hp1 := TreeR.lt_trans hpc hc1
  refine ⟨⟨hp,hpe,hp1⟩,?_⟩
  have hw' : unitWeight i y = H*(𝟙+t) := by cases i <;> rfl
  have hwlo : H ≤ unitWeight i y := by
    rw [hw']
    have hh := TreeR.le_of_lt (above (x:=(𝟙:F)) ht)
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hh
    rwa [mul_one] at h
  have hwhi : unitWeight i y < 𝟙 := by
    rw [hw']
    have h := TreeR.add_lt_add_right 𝟙 ht1
    rw [add_comm t 𝟙] at h
    have z := TreeR.mul_lt_mul_of_pos_left c109_half_pos h
    rwa [show H*((𝟙:F)+𝟙)=𝟙 from by rw [left_distrib,mul_one,c109_half_double]] at z
  have hinc := profile_increment i 𝟙 𝟙 earlyQ x y
  have eq : (𝟙:Q)+ -earlyQ=lateQ := by
    calc
      (𝟙:Q)+ -earlyQ=(earlyQ+lateQ)+ -earlyQ := congrArg (fun z : Q => z+ -earlyQ) splitQ.symm
      _=lateQ := by rw [add_right_comm,add_neg_cancel,zero_add]
  rw [eq] at hinc
  let w := ofQ lateQ*unitWeight i y
  have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt late_bounds.1) hwlo
  have hu := TreeR.mul_lt_mul_of_pos_left late_bounds.1 hwhi
  rw [mul_one] at hu
  have hw1 : w < 𝟙 := TreeR.lt_trans hu late_bounds.2
  have hdw : excessProfile i x y < w := TreeR.lt_of_lt_of_le (TreeR.lt_trans hpd hdl) hl
  have ef : profile i 𝟙 earlyQ x y = (𝟙 + excessProfile i x y)+ -w := by
    change profile i 𝟙 𝟙 x y+ -profile i 𝟙 earlyQ x y=w at hinc
    have zz := congrArg (fun z : F => z + profile i 𝟙 earlyQ x y) hinc
    rw [add_assoc,neg_add_cancel,add_zero] at zz
    unfold excessProfile
    rw [zz,add_left_comm 𝟙,add_neg_cancel,add_zero,add_right_comm,add_neg_cancel,zero_add]
  rw [ef]
  constructor
  · have h := TreeR.add_lt_add_right (-w) hw1
    rw [add_neg_cancel] at h
    exact TreeR.lt_trans h (by
      have z := TreeR.add_lt_add_right (𝟙+ -w) hp
      rwa [zero_add,add_left_comm (excessProfile i x y) 𝟙,← add_assoc] at z)
  · have h := TreeR.add_lt_add_right (-w) hdw
    rw [add_neg_cancel] at h
    have z := TreeR.add_lt_add_right 𝟙 h
    rwa [zero_add,add_right_comm,add_comm (excessProfile i x y) 𝟙] at z

end CNNA.PaperEWaiting.LateLocal
