import Phase3_0271.D3EarlyProfile
import Phase3_0271.D3LateLocal

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal
open CNNA.PaperEWaiting.ActualCross CNNA.PaperEWaiting.Transverse
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.ChordWidth CNNA.PaperEWaiting.CrossExist
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.EarlyLocal

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def rotX (x y c t : F) := c*x + -(t*y)
def rotY (x y c t : F) := t*x+c*y

theorem unit_rotate (x y c t : F) (h : x*x+y*y=𝟙) (hn : c*c+t*t=𝟙) :
    rotX x y c t*rotX x y c t+rotY x y c t*rotY x y c t=𝟙 := by
  let X := PE.var o
  let Y := PE.var (s o)
  let C := PE.var (s (s o))
  let T := PE.var (s (s (s o)))
  let A := C*X+ -(T*Y)
  let B := T*X+C*Y
  have e := polyCheck_sound (lookup [x,y,c,t]) (show polyCheck (A*A+B*B) ((X*X+Y*Y)*(C*C+T*T))=true from by decide +kernel)
  change rotX x y c t*rotX x y c t+rotY x y c t*rotY x y c t=(x*x+y*y)*(c*c+t*t) at e
  rw [e,h,hn,mul_one]

private theorem bounded (x : F) : ∃ b : F, 𝟘 < b ∧ Tiny x b := by
  obtain ⟨n,h1,h2⟩ := TreeR.archimedean_abs x
  let B : F := 𝟙+TreeR.natR n
  have hp : 𝟘 < B := TreeR.lt_of_lt_of_le TreeR.zero_lt_one (by
    have h := TreeR.add_le_add_left (𝟙:F) (CNNA.PaperECompletion.num_nonneg n)
    rwa [add_zero] at h)
  have hB : TreeR.natR n ≤ B := by
    have h := TreeR.add_le_add_right (TreeR.natR n) (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
    rwa [zero_add] at h
  exact ⟨B,hp,(show Tiny x (TreeR.natR n) from ⟨TreeR.le_of_lt h2,TreeR.le_of_lt h1⟩).widen hB⟩

private theorem tiny_scale {x B t : F} (h : Tiny x B) (ht : 𝟘 ≤ t) : Tiny (x*t) (B*t) := by
  have a := TreeR.mul_le_mul_of_nonneg_left ht h.1
  have b := TreeR.mul_le_mul_of_nonneg_left ht h.2
  rw [mul_comm t (-B),neg_mul,mul_comm t x] at a
  rw [mul_comm t x,mul_comm t B] at b
  exact ⟨a,b⟩

theorem rotation_error (i : Bool) (f p : QStar) (x y : F) :
    ∃ B : F, 𝟘 < B ∧ ∀ c t : F, 𝟘 ≤ c → c ≤ 𝟙 → c*c+t*t=𝟙 → 𝟘 ≤ t → t ≤ 𝟙 →
      Tiny (profile i p f (rotX x y c t) (rotY x y c t)+ -profile i p f x y) (B*t) := by
  obtain ⟨a,ha,hA⟩ := bounded (slope i f x y)
  obtain ⟨b,hb,hB⟩ := bounded (signal i f x y)
  refine ⟨a+b,TreeR.lt_trans ha (above hb),?_⟩
  intro c t hc hcu hn ht htu
  have hd : 𝟘 ≤ 𝟙+ -c := gap_nonneg hcu
  have hdt : 𝟙+ -c ≤ t := TreeR.le_trans (gap_le_sine_square hc hcu hn) (by
    have h := TreeR.mul_le_mul_of_nonneg_left ht htu
    rwa [mul_one] at h)
  have hB' := (tiny_scale hB hd).widen (by
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hb) hdt
    exact h)
  have h := (tiny_scale hA ht).minus hB'
  rw [← right_distrib,← rotate_delta i f x y c t] at h
  unfold profile rotX rotY
  rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add]
  exact h

private theorem inv_of_pos (x : F) (h : 𝟘 < x) : ∃ u : F, x*u=𝟙 ∧ 𝟘 < u := by
  obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr h : RApart x 𝟘)
  exact ⟨u,hu,c109_pos_of_mul_pos h (by rw [mul_comm,hu]; exact TreeR.zero_lt_one)⟩

theorem early_neighborhood (i : Bool) (ε : F) (he : 𝟘 < ε) :
    ∃ x y r : F, x*x+y*y=𝟙 ∧ 𝟘 < r ∧
      ∀ c t : F, 𝟘 ≤ c → c ≤ 𝟙 → c*c+t*t=𝟙 → 𝟘 < t → t < r →
        let X := rotX x y c t
        let Y := rotY x y c t
        let l := ofQ (parity i)
        l+ -𝟙 < profile i (parity i) 𝟘 X Y ∧ profile i (parity i) 𝟘 X Y < l ∧
        l < profile i (parity i) earlyQ X Y ∧ profile i (parity i) earlyQ X Y < l+𝟙 ∧
        profile i (parity i) earlyQ X Y+ -l < ε := by
  obtain ⟨x,y,hn,hc,hs,hl,hu⟩ := early_live_cross i
  obtain ⟨B,r,a,b,_,hr,ha,hb,hw⟩ := positive_width_exists (L:=signal i earlyQ x y) hs
  obtain ⟨B',hB',herr⟩ := rotation_error i 𝟘 (parity i) x y
  let l := ofQ (parity i)
  let z := profile i (parity i) 𝟘 x y
  obtain ⟨m,hm,hmlo,hmhi⟩ := smaller (CNNA.PaperELag.gap_pos hl) (CNNA.PaperELag.gap_pos hu)
  obtain ⟨e,he',hee,he1⟩ := smaller he (TreeR.zero_lt_one (K:=QStar))
  obtain ⟨u,hi,hup⟩ := inv_of_pos b hb
  obtain ⟨v,hj,hvp⟩ := inv_of_pos B' hB'
  obtain ⟨r1,hr1,hr1r,hr1e⟩ := smaller hr (TreeR.mul_pos he' hup)
  obtain ⟨r2,hr2,hr2r,hr2m⟩ := smaller hr1 (TreeR.mul_pos hm hvp)
  obtain ⟨r3,hr3,hr3r,hr31⟩ := smaller hr2 (TreeR.zero_lt_one (K:=QStar))
  refine ⟨x,y,r3,hn,hr3,?_⟩
  intro c t hcn hcu hunit ht htr
  let X := rotX x y c t
  let Y := rotY x y c t
  have htr2 := TreeR.lt_trans htr hr3r
  have htr1 := TreeR.lt_trans htr2 hr2r
  have htrr := TreeR.lt_trans htr1 hr1r
  have htm := TreeR.lt_trans htr2 hr2m
  have hte := TreeR.lt_trans htr1 hr1e
  have ht1 := TreeR.lt_trans htr hr31
  have hbound := TreeR.mul_lt_mul_of_pos_left hB' htm
  rw [mul_left_comm B' m,hj,mul_one] at hbound
  have hbound' := TreeR.mul_lt_mul_of_pos_left hb hte
  rw [mul_left_comm b e,hi,mul_one] at hbound'
  have hp := herr c t hcn hcu hunit (TreeR.le_of_lt ht) (TreeR.le_of_lt ht1)
  have hpl : B'*t < z + -(l+ -𝟙) := TreeR.lt_trans hbound hmlo
  have hph : B'*t < l + -z := TreeR.lt_trans hbound hmhi
  let w := profile i (parity i) 𝟘 X Y
  change Tiny (w+ -z) (B'*t) at hp
  have hlo : l+ -𝟙 < w := by
    have e := TreeR.add_lt_add_right (l+ -𝟙) hpl
    rw [add_assoc,neg_add_cancel,add_zero] at e
    have h := TreeR.add_lt_add_right (-(B'*t)) e
    rw [add_right_comm,add_neg_cancel,zero_add] at h
    have k := TreeR.add_le_add_right z hp.1
    rw [add_assoc,neg_add_cancel,add_zero,add_comm (-(B'*t))] at k
    exact TreeR.lt_of_lt_of_le h k
  have hhi : w < l := by
    have e := TreeR.add_lt_add_right z hph
    rw [add_assoc,neg_add_cancel,add_zero] at e
    have k := TreeR.add_le_add_right z hp.2
    rw [add_assoc,neg_add_cancel,add_zero] at k
    exact TreeR.lt_of_le_of_lt k e
  have hpdelta : profile i (parity i) earlyQ X Y+ -l =
      slope i earlyQ x y*t + -(signal i earlyQ x y*(𝟙+ -c)) := by
    change profile i (parity i) earlyQ x y = l at hc
    rw [← hc,profile,profile,neg_add,add_add_add_comm,add_neg_cancel,zero_add]
    exact rotate_delta i earlyQ x y c t
  obtain ⟨ld,ud⟩ := hw c t hcn hcu hunit (TreeR.le_of_lt ht) (TreeR.le_of_lt htrr)
  rw [← hpdelta] at ld ud
  have hpd := TreeR.lt_of_le_of_lt ud hbound'
  have hp0 := TreeR.lt_of_lt_of_le (TreeR.mul_pos ha ht) ld
  have hp1 := TreeR.lt_trans hpd he1
  have hp' := TreeR.lt_trans hpd hee
  have hpo := TreeR.add_lt_add_right l hp0
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hpo
  have hpu := TreeR.add_lt_add_right l hp1
  rw [add_assoc,neg_add_cancel,add_zero,add_comm 𝟙] at hpu
  exact ⟨hlo,hhi,hpo,hpu,hp'⟩

end CNNA.PaperEWaiting.EarlyLocal
