import Phase3_0271.D3ActualIntervals

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ActualCross
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.DoseProfile

namespace CNNA.PaperEWaiting.EarlyProfile

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "num" => (TreeR.natR : TreeN → F)

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

theorem previous_profile (j : Child (r248Arity o)) (i p : Bool) (n : TreeN) :
    let k := ActualIntervals.block p n
    eval (weightPrefix (feed i) k) = num n + profile i (parity p) 𝟘 (phaseX k) (phaseY k) := by
  let k := ActualIntervals.block p n
  let a := profile i (parity p) earlyQ (phaseX k) (phaseY k)
  let b := profile i (parity p) 𝟘 (phaseX k) (phaseY k)
  let d := ofQ earlyQ*eval (feed i k)
  have h := parity_contact j i p true n
  change eval (input i true k) = num n+a at h
  rw [input,ite_eq_left rfl,eval_add,portion_eval] at h
  change eval (weightPrefix (feed i) k)+d = num n+a at h
  have e := profile_increment i (parity p) earlyQ 𝟘 (phaseX k) (phaseY k)
  rw [neg_zero,add_zero,← weight_actual i k] at e
  change a + -b = d at e
  have z := congrArg (fun x : F => x+b) e
  rw [add_assoc,neg_add_cancel,add_zero,add_comm d b] at z
  change a=b+d at z
  rw [z,← add_assoc] at h
  exact add_right_cancel h

def baseIndex (i : Bool) (n : TreeN) := if i then n else TreeN.succ n
def earlyBlock (i : Bool) (n : TreeN) := ActualIntervals.block i (baseIndex i n)

private theorem level_next (i : Bool) (n : TreeN) : num (baseIndex i n)+ofQ (parity i)=num (TreeN.succ n) := by
  cases i
  · change num (TreeN.succ n)+ofQ (𝟘:Q)=_
    rw [ofQ_zero,add_zero]
  · change num n+ofQ (𝟙:Q)=_
    rw [ofQ_one,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

theorem early_profile_start (j : Child (r248Arity o)) (i : Bool) (n : TreeN)
    (hpre : let k := earlyBlock i n
      ofQ (parity i)+ -𝟙 ≤ profile i (parity i) 𝟘 (phaseX k) (phaseY k) ∧
      profile i (parity i) 𝟘 (phaseX k) (phaseY k) < ofQ (parity i))
    (hpost : let k := earlyBlock i n
      ofQ (parity i) < profile i (parity i) earlyQ (phaseX k) (phaseY k) ∧
      profile i (parity i) earlyQ (phaseX k) (phaseY k) < ofQ (parity i)+𝟙) :
    let k := earlyBlock i n
    CNNA.PaperEWaiting.ActualCode.starts i true k=true ∧
    CNNA.PaperEWaiting.ActualCode.excess i true k=profile i (parity i) earlyQ (phaseX k) (phaseY k)+ -ofQ (parity i) := by
  let k := earlyBlock i n
  let z := num (baseIndex i n)
  let l := ofQ (parity i)
  have he : z+l=num (TreeN.succ n) := level_next i n
  have h0 : z+(l+ -𝟙)=num n := by
    rw [← add_assoc,he,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,add_assoc,add_neg_cancel,add_zero]
  have hp := previous_profile j i i (baseIndex i n)
  have h := parity_contact j i i true (baseIndex i n)
  change before i true k=z+profile i (parity i) 𝟘 (phaseX k) (phaseY k) at hp
  change eval (input i true k)=z+profile i (parity i) earlyQ (phaseX k) (phaseY k) at h
  have ha := TreeR.add_le_add_left z hpre.1
  rw [h0,← hp] at ha
  have hb := TreeR.add_lt_add_right z hpre.2
  change profile i (parity i) 𝟘 (phaseX k) (phaseY k)+z < l+z at hb
  rw [add_comm _ z,add_comm l z,← hp,he] at hb
  have hc := TreeR.add_lt_add_right z hpost.1
  change l+z < profile i (parity i) earlyQ (phaseX k) (phaseY k)+z at hc
  rw [add_comm l z,add_comm _ z,he,← h] at hc
  have hd := TreeR.add_lt_add_right z hpost.2
  change profile i (parity i) earlyQ (phaseX k) (phaseY k)+z < (l+𝟙)+z at hd
  rw [add_comm _ z,add_comm (l+𝟙) z,← h,← add_assoc,he,← TreeR.natR_one,← TreeR.natR_add,TreeN.add_one] at hd
  obtain ⟨hs,heq⟩ := interval_starts j i true k n ha hb hc hd
  refine ⟨hs,?_⟩
  rw [heq,h,← he,neg_add,add_add_add_comm,add_neg_cancel,zero_add]

end CNNA.PaperEWaiting.EarlyProfile
