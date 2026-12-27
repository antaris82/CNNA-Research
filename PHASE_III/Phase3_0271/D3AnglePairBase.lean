import Phase3_0271.D3CutoffRate
import Phase3_0271.D3AngleMetric

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAngle CNNA.PaperELag
open CNNA.PaperEWaiting.AngleDefect CNNA.PaperEWaiting.AngleMetric CNNA.PaperEWaiting.ActualCode
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.AnglePairBase

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem neglt {a b : F} (h : a<b) : -b< -a := by
  have t:=TreeR.add_lt_add_right (-b) h
  rw [add_neg_cancel] at t
  have z:=TreeR.add_lt_add_right (-a) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

private theorem H_le_one : H≤(𝟙:F) := by
  rw [← halfR_agree,← ofQ_one]
  exact ofQ_le_ofQ (TOField.le_of_lt ff_ew_half_facts.2.2)

private theorem ordinate_le_one (x : Quad) (h : Inside x) : ordinate x≤𝟙 := by
  apply r67C_le_of_sq_le _ 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
  rw [ord_square x h,mul_one]
  have z:=TreeR.add_le_add_left (𝟙:F) (TreeR.neg_le_neg (c109_mul_self_nonneg (eval x)))
  rwa [neg_zero,add_zero] at z

private theorem neg_inside (x : Quad) (hx : Inside x) : Inside (qneg x) := by
  unfold Inside
  rw [eval_neg]
  have a:=TreeR.neg_le_neg hx.2
  have b:=TreeR.neg_le_neg hx.1
  rw [neg_neg] at b
  exact ⟨a,b⟩

private theorem ordinate_neg (x : Quad) (hx : Inside x) : ordinate (qneg x)=ordinate x := by
  apply r83C_nonneg_square_root_unique _ _ (ord_nonneg _) (ord_nonneg _)
  rw [ord_square _ (neg_inside x hx),ord_square x hx,eval_neg,neg_mul_neg]

theorem center_offset_bound (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x) :
    𝟘≤H+ -A x ∧ H+ -A x≤eval x+eval x := by
  have he : H+ -A x=H*A (qneg (T x)) := by
    rw [positive x hp,CNNA.PaperEAngle.opposite,left_distrib,mul_one,mul_neg]
  have h0:=r84C_mul_nonneg (TreeR.le_of_lt c109_half_pos) (CNNA.PaperEAngle.range (qneg (T x))).1
  rw [← he] at h0
  refine ⟨h0,?_⟩
  letI := decideLt (qconst halfQ) x
  by_cases hb : eval (qconst halfQ)<eval x
  · have h := TreeR.le_of_lt hb
    rw [eval_const,halfR_agree] at h
    have h' := TreeR.add_le_add_left H (TreeR.neg_le_neg (CNNA.PaperEAngle.range x).1)
    rw [neg_zero,add_zero] at h'
    exact TreeR.le_trans h' (TreeR.le_trans h (by
      have h := TreeR.add_le_add_left (eval x) hp
      rwa [add_zero] at h))
  · have hH : eval x≤H := TreeR.le_of_not_lt (fun t => hb (by rw [eval_const,halfR_agree]; exact t))
    have hsq := TreeR.mul_le_mul_of_nonneg_left hp hH
    rw [mul_comm (eval x) H] at hsq
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hH
    have Hsq : H*H=ofQ quarterQ := by rw [← halfR_agree,← ofQ_mul,CNNA.PaperEWaiting.Crossing.half_square]
    have hs := TreeR.le_trans hsq hh
    have hs2 := TreeR.add_le_add hs hs
    rw [Hsq,← ofQ_add,quarter_double,halfR_agree] at hs2
    have ht := TreeR.add_le_add_right (-𝟙:F) (TreeR.le_trans hs2 H_le_one)
    rw [add_neg_cancel,← eval_T] at ht
    have hT := TreeR.neg_le_neg ht
    rw [neg_zero,← eval_neg] at hT
    have hz:=angle_le_double_sine (qneg (T x)) (neg_inside (T x) (inside_T x hx)) hT
    rw [ordinate_neg (T x) (inside_T x hx),ord_double_pos x hx hp] at hz
    have hB:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hz
    rw [← he,left_distrib,half_split] at hB
    have h' := TreeR.mul_le_mul_of_nonneg_left (by
      have t:=TreeR.add_le_add hp hp
      rwa [zero_add] at t) (ordinate_le_one x hx)
    rw [mul_one] at h'
    exact TreeR.le_trans hB h'

theorem mixed_angle_bound (x y : Quad) (hx : Inside x) (hy : Inside y)
    (hxn : eval x≤𝟘) (hyp : 𝟘≤eval y) :
    𝟘≤A x+ -A y ∧ A x+ -A y≤(eval y+ -eval x)+(eval y+ -eval x) := by
  have hneg := TreeR.neg_le_neg hxn
  rw [neg_zero,← eval_neg] at hneg
  have X:=center_offset_bound (qneg x) (neg_inside x hx) hneg
  have Y:=center_offset_bound y hy hyp
  have e : H+ -A (qneg x)=A x+ -H := by
    rw [CNNA.PaperEAngle.opposite,← c109_half_double,neg_add,neg_neg]
    let U:=PE.var o
    let V:=PE.var (s o)
    exact polyCheck_sound (lookup [H,A x]) (show polyCheck (U+(-(U+U)+V)) (V+ -U)=true from by decide +kernel)
  rw [eval_neg,e] at X
  have eq : (A x+ -H)+(H+ -A y)=A x+ -A y := by
    let U:=PE.var o
    let V:=PE.var (s o)
    let Z:=PE.var (s (s o))
    exact polyCheck_sound (lookup [A x,A y,H]) (show polyCheck ((U+ -Z)+(Z+ -V)) (U+ -V)=true from by decide +kernel)
  have h := TreeR.add_le_add X.1 Y.1
  rw [zero_add,eq] at h
  have h' := TreeR.add_le_add X.2 Y.2
  rw [eq,add_add_add_comm,add_comm (-eval x)] at h'
  exact ⟨h,h'⟩

end CNNA.PaperEWaiting.AnglePairBase
