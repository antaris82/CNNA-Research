import Phase3_0271.D3ContactCross
import Phase3_0270.IntrinsicCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.DoseProfile
open CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.CrossIncrement
open CNNA.PaperEWaiting.ActualCross CNNA.IntrinsicCounter
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag

namespace CNNA.PaperEWaiting.ActualIntervals

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → Q)
local notation "H" => c109Half
local notation "S" => r162SqrtSevenReal
local notation "Spec" => ffDRPExactRealDrainSpec

def block (p : Bool) (n : TreeN) := if p then s (n+n) else n+n

def phaseX (k : TreeN) : F := ofQ (C k)
def phaseY (k : TreeN) : F := ofQ (Y k)*S

theorem phase_unit_actual (j : Child (r248Arity o)) (k : TreeN) :
    phaseX k*phaseX k+phaseY k*phaseY k=𝟙 := by
  unfold phaseX phaseY C Y
  have h := CNNA.PaperFNativeBinary.phase_unit j (k+k)
  exact h

private theorem half_index (p : Bool) (n : TreeN) (f : Q) :
    cn (block p n)*halfQ + f*halfQ = cn n+halfQ*(parity p+f) := by
  have ha : (cn n+cn n)*halfQ=cn n := by rw [right_distrib,← left_distrib,half_double,mul_one]
  cases p
  · change cn (n+n)*halfQ+f*halfQ=cn n+halfQ*(𝟘+f)
    rw [natCast_add,ha,zero_add,mul_comm f]
  · change cn (s (n+n))*halfQ+f*halfQ=cn n+halfQ*(𝟙+f)
    rw [← TreeN.add_one,natCast_add,natCast_add,natCast_one,right_distrib,ha,one_mul,left_distrib,mul_one,add_assoc,mul_comm f]

theorem parity_contact (j : Child (r248Arity o)) (i p early : Bool) (n : TreeN) :
    eval (input i early (block p n)) = num n +
      profile i (parity p) (share early) (phaseX (block p n)) (phaseY (block p n)) := by
  have e := actual_reading j i early (block p n)
  dsimp only at e
  rw [half_index,center,ofQ_add,add_assoc] at e
  unfold profile center phaseX phaseY
  rw [e]
  let T := PE.var o
  let A := PE.var (s o)
  let B := PE.var (s (s o))
  let C := PE.var (s (s (s o)))
  exact polyCheck_sound (lookup [num n,ofQ (halfQ*(parity p+share early)),cA i,
      Transverse.signal i (share early) (ofQ (CNNA.PaperEWaiting.DoseProfile.C (block p n))) (ofQ (Y (block p n))*S)]) (show polyCheck
    ((T+A)+(-B+C)) (T+((A+ -B)+C)) = true from by decide +kernel)

private theorem next_num (n : TreeN) : num (s n)=num n+𝟙 := by
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

def before (i early : Bool) (k : TreeN) : F := if early then eval (weightPrefix (feed i) k) else eval (input i true k)
def beforeBook (i early : Bool) (k : TreeN) : TreeN × Quad := if early then run 𝟘 (feed i) k else book i true k

theorem weight_actual (i : Bool) (k : TreeN) : eval (feed i k)=unitWeight i (phaseY k) := by
  have h := CNNA.PaperECarry.doubled k
  have e : H*phaseY k = ofQ ((phaseOrbit k).1*(phaseOrbit k).2)*S := by
    unfold phaseY Y
    rw [show (phaseOrbit (k+k)).2 = ((𝟙:Q)+𝟙)*((phaseOrbit k).1*(phaseOrbit k).2) from h,
      ofQ_mul,ofQ_add,ofQ_one,← mul_assoc,← mul_assoc H,left_distrib,mul_one,c109_half_double,one_mul]
  cases i
  · change eval (weight k) = H*(𝟙+phaseY k)
    unfold weight eval
    dsimp only
    rw [halfR_agree,left_distrib,mul_one,e]
  · change eval (counterWeight k) = H*(𝟙+ -phaseY k)
    unfold counterWeight eval
    dsimp only
    rw [halfR_agree,ofQ_neg,neg_mul,left_distrib,mul_one,mul_neg,e]

theorem before_spec (i early : Bool) (k : TreeN) :
    Spec (before i early k) (beforeBook i early k).1 (eval (beforeBook i early k).2) := by
  cases early
  · have h := substep_spec i true k
    rw [(contact_book i true k).1,(contact_book i true k).2] at h
    exact h
  · have h := calibrated i k
    rw [(coincides i k).1,(coincides i k).2] at h
    exact h

theorem after_spec (i early : Bool) (k : TreeN) :
    Spec (eval (input i early k)) (book i early k).1 (eval (book i early k).2) := by
  have h := substep_spec i early k
  rw [(contact_book i early k).1,(contact_book i early k).2] at h
  exact h

theorem count_delta (j : Child (r248Arity o)) (i early : Bool) (k : TreeN) :
    (book i early k).1 = (beforeBook i early k).1 + (stepAt i early k).1 := by
  cases early
  · cases i
    · change (run 𝟘 weight k).1+(countStep (run 𝟘 weight k).2 (weight k)).1 =
        ((run 𝟘 weight k).1+(Substep.first weight k).1)+(Substep.second weight k).1
      rw [TreeN.add_assoc,← show (refined weight k).1=(Substep.first weight k).1+(Substep.second weight k).1 from rfl,(native_refinement j k).1]
    · change (run 𝟘 counterWeight k).1+(countStep (run 𝟘 counterWeight k).2 (counterWeight k)).1 =
        ((run 𝟘 counterWeight k).1+(Substep.first counterWeight k).1)+(Substep.second counterWeight k).1
      rw [TreeN.add_assoc,← show (refined counterWeight k).1=(Substep.first counterWeight k).1+(Substep.second counterWeight k).1 from rfl,(native_refinement j k).2]
  · rfl

private theorem interval_spec {a : F} {m : TreeN} (hl : num m ≤ a) (hu : a < num (s m)) :
    Spec a m (a+ -num m) := by
  have h := TreeR.add_le_add_right (-num m) hl
  rw [add_neg_cancel] at h
  have h' := TreeR.add_lt_add_right (-num m) hu
  rw [next_num,add_right_comm,add_neg_cancel,zero_add] at h'
  exact ⟨by rw [add_left_comm,add_neg_cancel,add_zero],h,h'⟩

theorem interval_starts (j : Child (r248Arity o)) (i early : Bool) (k m : TreeN)
    (hl : num m ≤ before i early k) (hu : before i early k < num (s m))
    (hnew : num (s m) < eval (input i early k))
    (hcap : eval (input i early k) < num (s (s m))) :
    starts i early k=true ∧ excess i early k=eval (input i early k)+ -num (s m) := by
  have a := maximal_unique (paid (before_spec i early k)) (paid (interval_spec hl hu))
  have b := maximal_unique (paid (after_spec i early k)) (paid (interval_spec (TreeR.le_of_lt hnew) hcap))
  have eq := count_delta j i early k
  rw [a,b,← TreeN.add_one] at eq
  have hs : (stepAt i early k).1=u := (TreeN.add_left_cancel eq).symm
  have h : starts i early k=true := by rw [starts,hs]; rfl
  refine ⟨h,?_⟩
  unfold excess excessQ
  rw [ite_eq_left h]
  exact (exact_bin_unique (after_spec i early k) (interval_spec (TreeR.le_of_lt hnew) hcap)).2

theorem late_profile_start (j : Child (r248Arity o)) (i : Bool) (n : TreeN)
    (hpre : let k := block true n
      𝟘 ≤ profile i 𝟙 earlyQ (phaseX k) (phaseY k) ∧
      profile i 𝟙 earlyQ (phaseX k) (phaseY k) < 𝟙)
    (hpost : let k := block true n
      𝟙 < profile i 𝟙 𝟙 (phaseX k) (phaseY k) ∧
      profile i 𝟙 𝟙 (phaseX k) (phaseY k) < 𝟙+𝟙) :
    let k := block true n
    starts i false k=true ∧ excess i false k = profile i 𝟙 𝟙 (phaseX k) (phaseY k)+ -𝟙 := by
  let k := block true n
  have ha := parity_contact j i true true n
  have hb := parity_contact j i true false n
  change eval (input i true k) = num n+profile i 𝟙 earlyQ (phaseX k) (phaseY k) at ha
  change eval (input i false k) = num n+profile i 𝟙 𝟙 (phaseX k) (phaseY k) at hb
  have hl := TreeR.add_le_add_left (num n) hpre.1
  rw [add_zero,← ha] at hl
  have hu := TreeR.add_lt_add_right (num n) hpre.2
  rw [add_comm (profile i 𝟙 earlyQ (phaseX k) (phaseY k)),← ha,add_comm 𝟙,← next_num] at hu
  have hnew := TreeR.add_lt_add_right (num n) hpost.1
  rw [add_comm 𝟙,← next_num,add_comm (profile i 𝟙 𝟙 (phaseX k) (phaseY k)),← hb] at hnew
  have hcap := TreeR.add_lt_add_right (num n) hpost.2
  rw [add_comm (profile i 𝟙 𝟙 (phaseX k) (phaseY k)),← hb,add_comm (𝟙+𝟙),← add_assoc,← next_num,← next_num] at hcap
  obtain ⟨hs,he⟩ := interval_starts j i false k n hl hu hnew hcap
  refine ⟨hs,?_⟩
  rw [he,hb,next_num,neg_add,add_add_add_comm,add_neg_cancel,zero_add]

end CNNA.PaperEWaiting.ActualIntervals
