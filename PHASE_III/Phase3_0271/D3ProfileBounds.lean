import Phase3_0271.D3AngularWidth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag
open CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.Transverse
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.ActualCross
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.ProfileBounds

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem inv_bound : sevenInv < quarterQ := by
  have h : (𝟙:Q)+𝟙+(𝟙+𝟙) < r162SevenQ := by
    rw [r162SevenQ_eq_natCast]
    have a : (𝟙:Q)+𝟙+(𝟙+𝟙) = natCast (K:=Q) (s (s (s (s o)))) := by
      change (𝟙:Q)+𝟙+(𝟙+𝟙) = 𝟙+(𝟙+(𝟙+(𝟙+𝟘)))
      rw [add_zero,add_assoc]
    rw [a]
    exact natCast_lt (by decide)
  have h4 : 𝟘 < (𝟙:Q)+𝟙+(𝟙+𝟙) := TOField.lt_trans TOField.zero_lt_one
    (TOField.lt_trans (TOField.lt_add_of_pos_right TOField.zero_lt_one) (TOField.lt_add_of_pos_right (TOField.lt_trans TOField.zero_lt_one (TOField.lt_add_of_pos_right TOField.zero_lt_one))))
  have hi := TOField.inv_lt_inv h4 h
  have he : inv ((𝟙:Q)+𝟙+(𝟙+𝟙))=quarterQ := by
    let t:=((𝟙:Q)+𝟙)+(𝟙+𝟙)
    have hmul : t*quarterQ=𝟙 := by
      unfold t
      rw [right_distrib,right_distrib (𝟙:Q),one_mul,quarter_double,half_double]
    have h' := congrArg (fun x : Q => inv t*x) hmul
    rw [← mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos h4),one_mul,mul_one] at h'
    exact h'.symm
  rwa [he] at hi

private theorem radius_lt (f : Q) (hf : 𝟘≤f) (hu : f≤𝟙) : ofQ (radiusSquared f)<H*H := by
  have h := TOField.add_le_add_left 𝟙 (TOField.neg_le_neg hu)
  rw [add_neg_cancel] at h
  have hn := TOField.mul_nonneg (TOField.le_of_lt quarter_pos) (TOField.mul_nonneg hf h)
  have hh := TOField.add_le_add_left sevenInv (TOField.neg_le_neg hn)
  rw [neg_zero,add_zero] at hh
  have h' := TOField.lt_of_le_of_lt hh inv_bound
  rw [← halfR_agree,← ofQ_mul,CNNA.PaperEWaiting.Crossing.half_square]
  exact ofQ_lt_ofQ h'

private theorem strict_square_bound (x : F) (h : x*x<H*H) : -H<x ∧ x<H := by
  have hx:=r67C_le_of_sq_le x H (TreeR.le_of_lt c109_half_pos) (TreeR.le_of_lt h)
  have hnx:=r67C_le_of_sq_le (-x) H (TreeR.le_of_lt c109_half_pos) (by rw [neg_mul_neg]; exact TreeR.le_of_lt h)
  have hp:=CNNA.PaperELag.gap_pos h
  have fact : (H+ -x)*(H+x)=H*H+ -(x*x) := by
    let A:=PE.var o
    let B:=PE.var (s o)
    exact polyCheck_sound (lookup [H,x]) (show polyCheck ((A+ -B)*(A+B)) (A*A+ -(B*B))=true from by decide +kernel)
  rw [← fact] at hp
  have hx' : 𝟘≤H+ -x := by
    have t:=TreeR.add_le_add_right (-x) hx
    rwa [add_neg_cancel] at t
  have hnx' : 𝟘≤H+x := by
    have t:=TreeR.add_le_add_right x hnx
    rwa [neg_add_cancel] at t
  have h1 : 𝟘<H+ -x := by
    rcases apart_of_apart_mul_left (Or.inr hp) with z|z
    · exact False.elim (TreeR.not_lt_of_le hx' z)
    · exact z
  have h2 : 𝟘<H+x := by
    rcases apart_of_apart_mul_right (Or.inr hp) with z|z
    · exact False.elim (TreeR.not_lt_of_le hnx' z)
    · exact z
  have h1' := TreeR.add_lt_add_right x h1
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at h1'
  have h2' := TreeR.add_lt_add_right (-H) h2
  rw [zero_add,add_right_comm H,add_neg_cancel,zero_add] at h2'
  exact ⟨h2',h1'⟩

theorem profile_range (i p : Bool) (f : Q) (hf : 𝟘≤f) (hu : f≤𝟙) (x y : F) (hn : x*x+y*y=𝟙) :
    -(𝟙:F)<profile i (parity p) f x y ∧ profile i (parity p) f x y<𝟙+𝟙 := by
  have hC := coeff_radius i f
  have hS := signal_slope i f x y hn
  have hlim := radius_lt f hf hu
  have hc := TreeR.add_le_add_left (cA i*cA i) (c109_mul_self_nonneg (cB i f))
  rw [add_zero,hC] at hc
  have hsig := TreeR.add_le_add_left (signal i f x y*signal i f x y) (c109_mul_self_nonneg (slope i f x y))
  rw [add_zero,hS] at hsig
  obtain ⟨ha,ha'⟩ := strict_square_bound (cA i) (TreeR.lt_of_le_of_lt hc hlim)
  obtain ⟨hb,hb'⟩ := strict_square_bound (signal i f x y) (TreeR.lt_of_le_of_lt hsig hlim)
  have hpa : 𝟘≤parity p ∧ parity p≤(𝟙:Q) := by
    cases p
    · exact ⟨TOField.le_refl _,TOField.le_of_lt TOField.zero_lt_one⟩
    · exact ⟨TOField.le_of_lt TOField.zero_lt_one,TOField.le_refl _⟩
  have hp0 := TOField.add_le_add hpa.1 hf
  rw [zero_add] at hp0
  have hp1 := TOField.add_le_add hpa.2 hu
  have h0 := TOField.mul_nonneg (TOField.le_of_lt ff_ew_half_facts.2.1) hp0
  have h1 := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ff_ew_half_facts.2.1) hp1
  change halfQ*(parity p+f)≤halfQ*((𝟙:Q)+𝟙) at h1
  rw [show halfQ*((𝟙:Q)+𝟙)=𝟙 from by rw [left_distrib,mul_one,half_double]] at h1
  have h0' := ofQ_le_ofQ h0
  rw [ofQ_zero] at h0'
  have h1' := ofQ_le_ofQ h1
  rw [ofQ_one] at h1'
  have hneg : -H < -cA i := by
    have z:=TreeR.add_lt_add_right (-H) ha'
    rw [add_neg_cancel] at z
    have t:=TreeR.add_lt_add_right (-cA i) z
    rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at t
  have hpos : -cA i < H := by
    have z:=TreeR.add_lt_add_right H ha
    rw [neg_add_cancel] at z
    have t:=TreeR.add_lt_add_right (-cA i) z
    rwa [zero_add,add_right_comm (cA i),add_neg_cancel,zero_add] at t
  have l := TreeR.add_lt_add_right (-H) hneg
  rw [← neg_add,c109_half_double,add_comm (-cA i) (-H)] at l
  have l' := TreeR.add_le_add_left (-cA i) (TreeR.le_of_lt hb)
  rw [add_comm (-cA i) (-H)] at l'
  have lo := TreeR.lt_of_lt_of_le l l'
  have z := TreeR.add_le_add_right (-cA i+signal i f x y) h0'
  rw [zero_add] at z
  have low := TreeR.lt_of_lt_of_le lo z
  rw [← add_assoc] at low
  have u := TreeR.add_lt_add_right (signal i f x y) hpos
  have v := TreeR.add_le_add_left H (TreeR.le_of_lt hb')
  have hi := TreeR.lt_of_lt_of_le u v
  rw [c109_half_double] at hi
  have hh := TreeR.add_le_add_right (-cA i+signal i f x y) h1'
  have hue:=TreeR.add_lt_add_right 𝟙 hi
  rw [add_comm (-cA i+signal i f x y) 𝟙] at hue
  have high := TreeR.lt_of_le_of_lt hh hue
  rw [← add_assoc] at high
  exact ⟨low,high⟩

end CNNA.PaperEWaiting.ProfileBounds
