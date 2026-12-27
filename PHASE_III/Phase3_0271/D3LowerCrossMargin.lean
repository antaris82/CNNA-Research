import Phase3_0271.D3ActualWaitUpper
import Phase3_0271.D3EarlyLocal

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ActualCross CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.DoseProfile
open CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.CrossExist CNNA.PaperEWaiting.EarlyLocal
open CNNA.PaperEWaiting.TransverseStability CNNA.PaperEWaiting.ProfileRadius CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.LowerCrossMargin
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

def contactParity (i e : Bool) : Bool := if e then i else true
def contactLevel (i e : Bool) : F := ofQ (parity (contactParity i e))
def preFrac (e : Bool) : Q := if e then 𝟘 else earlyQ

def preValue (i e : Bool) (x y : F) : F :=
  profile i (parity (contactParity i e)) (preFrac e) x y

def postValue (i e : Bool) (x y : F) : F :=
  profile i (parity (contactParity i e)) (share e) x y

theorem live_cross (i e : Bool) :
    ∃ x y : F, x*x+y*y=𝟙 ∧ postValue i e x y=contactLevel i e ∧
      𝟘<slope i (share e) x y ∧ preValue i e x y<contactLevel i e := by
  cases e
  · obtain ⟨x,y,h,hp,hs,_,ha⟩:=late_live_cross i
    refine ⟨x,y,h,?_,hs,?_⟩
    · change profile i 𝟙 𝟙 x y=ofQ (𝟙:Q)
      rwa [ofQ_one]
    · change profile i 𝟙 earlyQ x y<ofQ (𝟙:Q)
      rwa [ofQ_one]
  · obtain ⟨x,y,h,hp,hs,_,ha⟩:=early_live_cross i
    exact ⟨x,y,h,hp,hs,ha⟩

private theorem square_strict {a b : F} (ha : 𝟘≤a) (hab : a<b) : a*a<b*b := by
  have h1:=TreeR.mul_le_mul_of_nonneg_left ha (TreeR.le_of_lt hab)
  have h2:=TreeR.mul_lt_mul_of_pos_left (TreeR.lt_of_le_of_lt ha hab) hab
  rw [mul_comm b a] at h2
  exact TreeR.lt_of_le_of_lt h1 h2

theorem sine_pair (t : F) (ht : 𝟘<t) (ht1 : t+t<𝟙) :
    ∃ c : F, H≤c ∧ c≤𝟙 ∧ c*c+t*t=𝟙 := by
  have ht' : t<𝟙 := TreeR.lt_trans (above ht) ht1
  have hs : t*t≤t := by
    have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) (TreeR.le_of_lt ht')
    rwa [mul_one] at z
  let c:=r84C_sqrtR (𝟙+ -(t*t))
  have hg : 𝟘<𝟙+ -(t*t) := gap_pos (TreeR.lt_of_le_of_lt hs ht')
  have hc : c*c=𝟙+ -(t*t) := r84C_sqrtR_square _ (TreeR.le_of_lt hg)
  have hn : 𝟘≤c := r84C_sqrtR_nonneg _
  have hcu : c≤𝟙 := by
    apply r67C_le_of_sq_le c 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [hc,mul_one]
    have v:=TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg (c109_mul_self_nonneg t))
    rwa [neg_zero,add_zero] at v
  have hl : H≤c := by
    apply TreeR.le_of_not_lt
    intro h
    have w:=square_strict hn h
    have hh : t<H := by
      have z:=TreeR.mul_lt_mul_of_pos_left c109_half_pos ht1
      rwa [left_distrib H t t,half_split,mul_one] at z
    have htH := TreeR.lt_of_le_of_lt hs hh
    have hcH : H<c*c := by
      have v:=TreeR.add_lt_add_right (-(t*t)) htH
      rw [add_neg_cancel] at v
      have a:=TreeR.add_lt_add_right H v
      rwa [zero_add,add_right_comm H (-(t*t)) H,c109_half_double,← hc] at a
    have hH : H*H≤H := by
      have h1 : H≤𝟙 := by
        have z:=TreeR.add_le_add_left H (TreeR.le_of_lt c109_half_pos)
        rwa [add_zero,c109_half_double] at z
      have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h1
      rwa [mul_one] at z
    exact TreeR.not_lt_of_le hH (TreeR.lt_trans hcH w)
  exact ⟨c,hl,hcu,by rw [hc,add_assoc,neg_add_cancel,add_zero]⟩

theorem double_pair (c t : F) (hc : H≤c) (hcu : c≤𝟙) (hct : c*c+t*t=𝟙)
    (ht : 𝟘<t) (ht1 : t+t<𝟙) :
    let c2:=c*c+ -(t*t)
    let t2:=(c+c)*t
    𝟘≤c2 ∧ c2≤𝟙 ∧ c2*c2+t2*t2=𝟙 ∧ t≤t2 ∧ t2≤t+t := by
  dsimp only
  have ht' : t<𝟙 := TreeR.lt_trans (above ht) ht1
  have hsq : t*t≤t := by
    have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) (TreeR.le_of_lt ht')
    rwa [mul_one] at z
  have h2:=TreeR.le_trans (TreeR.add_le_add hsq hsq) (TreeR.le_of_lt ht1)
  have z:=TreeR.add_le_add_right (-(t*t)) h2
  rw [add_assoc,add_neg_cancel,add_zero,← hct,add_assoc,add_neg_cancel,add_zero] at z
  have zz:=TreeR.add_le_add_right (-(t*t)) z
  rw [add_neg_cancel] at zz
  have hc2 : c*c≤𝟙 := by
    have a:=TreeR.add_le_add_left (c*c) (c109_mul_self_nonneg t)
    rwa [add_zero,hct] at a
  have hc2' : c*c+ -(t*t)≤c*c := by
    have a:=TreeR.add_le_add_left (c*c) (TreeR.neg_le_neg (c109_mul_self_nonneg t))
    rwa [neg_zero,add_zero] at a
  have e : (c*c+ -(t*t))*(c*c+ -(t*t))+((c+c)*t)*((c+c)*t)=𝟙 := by
    let C:=PE.var o
    let T:=PE.var (s o)
    have h:=polyCheck_sound (lookup [c,t]) (show polyCheck
      ((C*C+ -(T*T))*(C*C+ -(T*T))+((C+C)*T)*((C+C)*T))
      ((C*C+T*T)*(C*C+T*T))=true from by decide +kernel)
    change _=(c*c+t*t)*(c*c+t*t) at h
    rwa [hct,mul_one] at h
  have hl:=TreeR.add_le_add hc hc
  rw [c109_half_double] at hl
  have htt:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) hl
  rw [mul_one,mul_comm t] at htt
  have htu:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) (TreeR.add_le_add hcu hcu)
  rw [mul_comm t (c+c),left_distrib,mul_one] at htu
  exact ⟨zz,TreeR.le_trans hc2' hc2,e,htt,htu⟩

theorem nonaxis_rotations (x y c t : F) (hn : x*x+y*y=𝟙) (hct : c*c+t*t=𝟙) (ht : 𝟘<t) :
    RApart (rotY x y c t) 𝟘 ∨ RApart (rotY x y (c*c+ -(t*t)) ((c+c)*t)) 𝟘 := by
  let c2:=c*c+ -(t*t)
  let t2:=(c+c)*t
  let X1:=rotX x y c t
  let Y1:=rotY x y c t
  let X2:=rotX x y c2 t2
  let Y2:=rotY x y c2 t2
  let X:=PE.var o
  let Y:=PE.var (s o)
  let C:=PE.var (s (s o))
  let T:=PE.var (s (s (s o)))
  let C2:=C*C+ -(T*T)
  let T2:=(C+C)*T
  have h:=polyCheck_sound (lookup [x,y,c,t]) (show polyCheck
    ((C*X+ -(T*Y))*(T2*X+C2*Y)+ -((C2*X+ -(T2*Y))*(T*X+C*Y)))
    ((C*C+T*T)*(X*X+Y*Y)*T)=true from by decide +kernel)
  change X1*Y2+ -(X2*Y1)=(c*c+t*t)*(x*x+y*y)*t at h
  rw [hct,hn,one_mul,one_mul] at h
  have hp : 𝟘<X1*Y2+ -(X2*Y1) := h.symm ▸ ht
  have ha:=TreeR.add_lt_add_right (X2*Y1) hp
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at ha
  rcases TreeR.lt_cotrans 𝟘 ha with a|a
  · exact Or.inl (apart_of_apart_mul_right (Or.inl a))
  · exact Or.inr (apart_of_apart_mul_right (Or.inr a))

theorem uniform_margin_point (i e : Bool) :
    ∃ ε margin C : F, 𝟘<ε ∧ 𝟘<margin ∧ 𝟘<C ∧ ∀ μ : F, 𝟘<μ→μ≤ε→
      ∃ x y : F, x*x+y*y=𝟙 ∧ RApart y 𝟘 ∧
        preValue i e x y+margin<contactLevel i e ∧
        C*μ≤postValue i e x y+ -(contactLevel i e) ∧
        postValue i e x y+ -(contactLevel i e)≤H*μ := by
  obtain ⟨x,y,hn,hpost,hs,hpre⟩:=live_cross i e
  let l:=contactLevel i e
  let f:=share e
  let p:=parity (contactParity i e)
  let z:=preValue i e x y
  have hg:=gap_pos hpre
  let m:=H*(l+ -z)
  have hm:=TreeR.mul_pos c109_half_pos hg
  obtain ⟨B,r,A,S,_,hr,hA,hS,hwidth⟩:=positive_width_exists (L:=signal i f x y) hs
  obtain ⟨T,hT,herr⟩:=rotation_error i (preFrac e) p x y
  obtain ⟨v,hv,hvT⟩:=positive_inverse T hT
  have hSS := TreeR.lt_trans hS (above (x:=S) hS)
  obtain ⟨u,hu,huS⟩:=positive_inverse (S+S) hSS
  let α:=H*u
  have hα:=TreeR.mul_pos c109_half_pos hu
  let C:=A*α
  have hC:=TreeR.mul_pos hA hα
  obtain ⟨r0,hr0,hr0r,hr01⟩:=smaller hr (TreeR.zero_lt_one (K:=QStar))
  obtain ⟨ρ,hρ,hρ0,hρm⟩:=smaller hr0 (TreeR.mul_pos hm hv)
  have hαα:=TreeR.lt_trans hα (above (x:=α) hα)
  obtain ⟨w,hw,hwα⟩:=positive_inverse (α+α) hαα
  let ε:=w*ρ
  have hε:=TreeR.mul_pos hw hρ
  refine ⟨ε,m,C,hε,hm,hC,?_⟩
  intro μ hμ hμε
  let t:=α*μ
  have ht:=TreeR.mul_pos hα hμ
  have ht2 : t+t≤ρ := by
    have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hαα) hμε
    change (α+α)*μ≤(α+α)*(w*ρ) at z
    rw [← mul_assoc,hwα,one_mul,right_distrib] at z
    exact z
  have ht1:=TreeR.lt_of_le_of_lt ht2 (TreeR.lt_trans hρ0 hr01)
  obtain ⟨c,hc,hcu,hct⟩:=sine_pair t ht ht1
  obtain ⟨hc2,hc2u,hct2,htt,htt'⟩:=double_pair c t hc hcu hct ht ht1
  let c2:=c*c+ -(t*t)
  let t2:=(c+c)*t
  have hPos (c' t' : F) (hc' : 𝟘≤c') (hcu' : c'≤𝟙) (hct' : c'*c'+t'*t'=𝟙)
      (htl : t≤t') (htu : t'≤t+t) :
      preValue i e (rotX x y c' t') (rotY x y c' t')+m<l ∧
      C*μ≤postValue i e (rotX x y c' t') (rotY x y c' t')+ -l ∧
      postValue i e (rotX x y c' t') (rotY x y c' t')+ -l≤H*μ := by
    have ht' := TreeR.lt_of_lt_of_le ht htl
    have htρ:=TreeR.le_trans htu ht2
    have htr:=TreeR.le_trans htρ (TreeR.le_of_lt (TreeR.lt_trans hρ0 hr0r))
    have htu1 := TreeR.le_trans htu (TreeR.le_of_lt ht1)
    have hp := herr c' t' hc' hcu' hct' (TreeR.le_of_lt ht') htu1
    let X:=rotX x y c' t'
    let Y:=rotY x y c' t'
    change Tiny (preValue i e X Y+ -z) (T*t') at hp
    have htM := TreeR.lt_of_le_of_lt htρ hρm
    have hTm:=TreeR.mul_lt_mul_of_pos_left hT htM
    rw [mul_left_comm T m,hvT,mul_one] at hTm
    have hpre' : preValue i e X Y<z+m := by
      have h:=TreeR.add_le_add_right z hp.2
      rw [add_assoc,neg_add_cancel,add_zero,add_comm] at h
      have h':=TreeR.add_lt_add_right z hTm
      rw [add_comm (T*t') z,add_comm m z] at h'
      exact TreeR.lt_of_le_of_lt h h'
    have hpre'' := TreeR.add_lt_add_right m hpre'
    have ez : z+m+m=l := by
      rw [add_assoc]
      change z+(H*(l+ -z)+H*(l+ -z))=l
      rw [half_split,add_comm z,add_assoc,neg_add_cancel,add_zero]
    rw [ez] at hpre''
    have epost : postValue i e X Y+ -l =
        slope i f x y*t' + -(signal i f x y*(𝟙+ -c')) := by
      change postValue i e x y=l at hpost
      rw [← hpost]
      unfold postValue profile
      rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add]
      exact CNNA.PaperEWaiting.ChordWidth.rotate_delta i f x y c' t'
    obtain ⟨lo,hi⟩:=hwidth c' t' hc' hcu' hct' (TreeR.le_of_lt ht') htr
    rw [← epost] at lo hi
    have eqL : A*t=C*μ := by change A*(α*μ)=(A*α)*μ; exact (mul_assoc A α μ).symm
    have eqU : S*(t+t)=H*μ := by
      change S*(α*μ+α*μ)=H*μ
      rw [← right_distrib,← mul_assoc,left_distrib S α α,← right_distrib]
      have eq : (S+S)*α=H := by
        unfold α
        rw [mul_left_comm (S+S) H,huS,mul_one]
      rw [eq]
    exact ⟨hpre'',TreeR.le_trans (by rw [← eqL]; exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hA) htl) lo,
      TreeR.le_trans hi (by rw [← eqU]; exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hS) htu)⟩
  rcases nonaxis_rotations x y c t hn hct ht with h|h
  · have hz:=hPos c t (TreeR.le_trans (TreeR.le_of_lt c109_half_pos) hc) hcu hct
      (TreeR.le_refl _) (TreeR.le_of_lt (above ht))
    exact ⟨rotX x y c t,rotY x y c t,unit_rotate x y c t hn hct,h,hz⟩
  · have hz:=hPos c2 t2 hc2 hc2u hct2 htt htt'
    exact ⟨rotX x y c2 t2,rotY x y c2 t2,unit_rotate x y c2 t2 hn hct2,h,hz⟩

end CNNA.PaperEWaiting.LowerCrossMargin
