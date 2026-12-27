import Phase3_0271.D3AngleStrict

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag
open CNNA.PaperEWaiting.ActualCross CNNA.PaperEWaiting.ContactCross
open CNNA.PaperEWaiting.EarlyLocal CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.EarlyInterior

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def Admissible (i : Bool) (ε x y : F) : Prop :=
  let l := ofQ (parity i)
  l+ -𝟙 < profile i (parity i) 𝟘 x y ∧ profile i (parity i) 𝟘 x y < l ∧
  l < profile i (parity i) earlyQ x y ∧ profile i (parity i) earlyQ x y < l+𝟙 ∧
  profile i (parity i) earlyQ x y+ -l < ε

private theorem small_unit (r : F) (hr : 𝟘 < r) : ∃ c t : F,
    𝟘 < c ∧ c≤𝟙 ∧ c*c+t*t=𝟙 ∧ 𝟘 < t ∧ t+t<r ∧ t+t<𝟙 := by
  obtain ⟨d,hd,hdr,hd1⟩ := smaller hr (TreeR.zero_lt_one (K:=QStar))
  let t:=H*d
  have ht := TreeR.mul_pos c109_half_pos hd
  have htd : t+t=d := half_split d
  have ht1 : t < 𝟙 := TreeR.lt_trans (half_smaller hd) hd1
  have ht2 : t*t < 𝟙 := by
    have z := TreeR.mul_lt_mul_of_pos_left ht ht1
    rw [mul_one] at z
    exact TreeR.lt_trans z ht1
  let c:=r84C_sqrtR (𝟙+ -(t*t))
  have hg := CNNA.PaperELag.gap_pos ht2
  have hc2 : c*c=𝟙+ -(t*t) := r84C_sqrtR_square _ (TreeR.le_of_lt hg)
  have hcn : 𝟘 ≤ c := r84C_sqrtR_nonneg _
  have hcp : 𝟘 < c := by
    have hp : RApart (c*c) 𝟘 := Or.inr (hc2.symm ▸ hg)
    rcases apart_of_apart_mul_left hp with z|z
    · exact False.elim (TreeR.not_lt_of_le hcn z)
    · exact z
  have hc1 : c≤𝟙 := by
    apply r67C_le_of_sq_le c 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [hc2,mul_one]
    have q := TreeR.add_le_add_left (𝟙:F) (TreeR.neg_le_neg (c109_mul_self_nonneg t))
    rwa [neg_zero,add_zero] at q
  refine ⟨c,t,hcp,hc1,by rw [hc2,add_assoc,neg_add_cancel,add_zero],ht,?_,?_⟩
  · rwa [htd]
  · rwa [htd]

private theorem double_unit (c t : F) (hc : 𝟘 < c) (hc1 : c≤𝟙) (hn : c*c+t*t=𝟙) (ht : 𝟘 < t)
    (htr : t+t<𝟙) : 𝟘 ≤ c*c+ -(t*t) ∧ c*c+ -(t*t) ≤ 𝟙 ∧
    (c*c+ -(t*t))*(c*c+ -(t*t))+((c+c)*t)*((c+c)*t)=𝟙 ∧
    𝟘 < (c+c)*t ∧ (c+c)*t ≤ t+t := by
  have h1 : t < 𝟙 := TreeR.lt_trans (above ht) htr
  have hs : t*t ≤ t := by
    have z := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) (TreeR.le_of_lt h1)
    rwa [mul_one] at z
  have hd : t*t+t*t ≤ 𝟙 := TreeR.le_trans (TreeR.add_le_add hs hs) (TreeR.le_of_lt htr)
  have hh := TreeR.add_le_add_right (-(t*t)) hd
  rw [add_assoc,add_neg_cancel,add_zero,← hn,add_assoc,add_neg_cancel,add_zero] at hh
  have hh' := TreeR.add_le_add_right (-(t*t)) hh
  rw [add_neg_cancel] at hh'
  have hcc : c*c≤𝟙 := by
    have e := TreeR.add_le_add_left (c*c) (c109_mul_self_nonneg t)
    rwa [add_zero,hn] at e
  have hcc2 := TreeR.add_le_add_left (c*c) (TreeR.neg_le_neg (c109_mul_self_nonneg t))
  rw [neg_zero,add_zero] at hcc2
  have he : (c*c+ -(t*t))*(c*c+ -(t*t))+((c+c)*t)*((c+c)*t)=𝟙 := by
    let C := PE.var o
    let T := PE.var (s o)
    have z := polyCheck_sound (lookup [c,t]) (show polyCheck
      ((C*C+ -(T*T))*(C*C+ -(T*T))+((C+C)*T)*((C+C)*T))
      ((C*C+T*T)*(C*C+T*T))=true from by decide +kernel)
    change _ = (c*c+t*t)*(c*c+t*t) at z
    rw [hn,mul_one] at z
    exact z
  have ht' := TreeR.mul_pos (TreeR.lt_trans hc (above hc)) ht
  have hm := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) (TreeR.add_le_add hc1 hc1)
  rw [mul_comm t (c+c),left_distrib,mul_one] at hm
  exact ⟨hh',TreeR.le_trans hcc2 hcc,he,ht',hm⟩

private theorem determinant (x y c t : F) (hn : x*x+y*y=𝟙) (hct : c*c+t*t=𝟙) :
    rotX x y c t * rotY x y (c*c+ -(t*t)) ((c+c)*t) +
      -(rotX x y (c*c+ -(t*t)) ((c+c)*t) * rotY x y c t)=t := by
  let X := PE.var o
  let Y := PE.var (s o)
  let C := PE.var (s (s o))
  let T := PE.var (s (s (s o)))
  let C2 := C*C+ -(T*T)
  let T2 := (C+C)*T
  have h := polyCheck_sound (lookup [x,y,c,t]) (show polyCheck
    ((C*X+ -(T*Y))*(T2*X+C2*Y)+ -((C2*X+ -(T2*Y))*(T*X+C*Y)))
    ((C*C+T*T)*(X*X+Y*Y)*T)=true from by decide +kernel)
  change _ = (c*c+t*t)*(x*x+y*y)*t at h
  rw [hct,hn,one_mul,one_mul] at h
  exact h

theorem early_interior (i : Bool) (ε : F) (hε : 𝟘 < ε) :
    ∃ X Y : F, X*X+Y*Y=𝟙 ∧ RApart Y 𝟘 ∧ Admissible i ε X Y := by
  obtain ⟨x,y,r,hn,hr,hw⟩ := early_neighborhood i ε hε
  obtain ⟨c,t,hc,hc1,hct,ht,htr,htr1⟩ := small_unit r hr
  obtain ⟨hc2,hc21,hn2,ht2,ht21⟩ := double_unit c t hc hc1 hct ht htr1
  let c2 := c*c+ -(t*t)
  let t2 := (c+c)*t
  let X1 := rotX x y c t
  let Y1 := rotY x y c t
  let X2 := rotX x y c2 t2
  let Y2 := rotY x y c2 t2
  have he := determinant x y c t hn hct
  change X1*Y2+ -(X2*Y1)=t at he
  have hp : 𝟘 < X1*Y2+ -(X2*Y1) := he.symm ▸ ht
  have ha := TreeR.add_lt_add_right (X2*Y1) hp
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at ha
  rcases TreeR.lt_cotrans 𝟘 ha with a|a
  · have hh : RApart (X2*Y1) 𝟘 := Or.inl a
    exact ⟨X1,Y1,unit_rotate x y c t hn hct,apart_of_apart_mul_right hh,
      hw c t (TreeR.le_of_lt hc) hc1 hct ht (TreeR.lt_trans (above ht) htr)⟩
  · have hh : RApart (X1*Y2) 𝟘 := Or.inr a
    exact ⟨X2,Y2,unit_rotate x y c2 t2 hn hn2,apart_of_apart_mul_right hh,
      hw c2 t2 hc2 hc21 hn2 ht2 (TreeR.lt_of_le_of_lt ht21 htr)⟩

end CNNA.PaperEWaiting.EarlyInterior
