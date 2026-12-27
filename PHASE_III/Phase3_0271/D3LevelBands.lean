import Phase3_0271.D3ActualCutoff
import Phase3_0271.D3ThresholdPartition

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperEWaiting CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.LampCutoff
open CNNA.PaperEWaiting.LampCutoffLimit CNNA.PaperEWaiting.ThresholdPartition
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.EarlyProfile
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualCross
open CNNA.PaperELag

open CNNA.PaperEWaiting.WaitingBands

namespace CNNA.PaperEWaiting.LevelBands

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxRecDepth 2048
set_option maxHeartbeats 50000

variable (p : N) (g : FFLateralSite)

def pre (i b e : Bool) (n : TreeN) : F :=
    let k:=ActualIntervals.block b n
    profile i (parity b) (if e then 𝟘 else earlyQ) (phaseX k) (phaseY k)

def post (i b e : Bool) (n : TreeN) : F :=
    let k:=ActualIntervals.block b n
    profile i (parity b) (share e) (phaseX k) (phaseY k)

private theorem pre_spec (j : Child (r248Arity o)) (i b e : Bool) (n : TreeN) :
    before i e (ActualIntervals.block b n)=num n+pre i b e n := by
  cases e
  · let k := ActualIntervals.block b n
    change eval (input i true k)=num n+profile i (parity b) earlyQ (phaseX k) (phaseY k)
    have h:=parity_contact j i b true n
    change eval (input i true k)=num n+profile i (parity b) earlyQ (phaseX k) (phaseY k) at h
    exact h
  · let k := ActualIntervals.block b n
    change eval (weightPrefix (feed i) k)=num n+profile i (parity b) 𝟘 (phaseX k) (phaseY k)
    exact previous_profile j i b n

private theorem post_spec (j : Child (r248Arity o)) (i b e : Bool) (n : TreeN) :
    eval (input i e (ActualIntervals.block b n))=num n+post i b e n := by
  have h := parity_contact j i b e n
  change eval (input i e (ActualIntervals.block b n))=num n+post i b e n at h
  exact h

private theorem rem_lt {a b c : F} (h : a+c<b+c) : a<b := by
  have t := TreeR.add_lt_add_right (-c) h
  rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at t

theorem mark_level (j : Child (r248Arity o)) (i b e : Bool) (n r : TreeN) (l : F)
    (hr : num r=num n+l) :
    (pre i b e n<l ∧ l<post i b e n) ↔
    (before i e (ActualIntervals.block b n)<num r ∧
     num r<eval (input i e (ActualIntervals.block b n))) := by
  rw [pre_spec j i b e n,post_spec j i b e n,hr]
  constructor
  · intro h
    have h1:=TreeR.add_lt_add_right (num n) h.1
    have h2:=TreeR.add_lt_add_right (num n) h.2
    rw [add_comm (pre i b e n),add_comm l] at h1
    rw [add_comm l,add_comm (post i b e n)] at h2
    exact ⟨h1,h2⟩
  · intro h
    have h1:=h.1
    have h2:=h.2
    rw [add_comm (num n),add_comm (num n)] at h1
    rw [add_comm (num n),add_comm (num n)] at h2
    exact ⟨rem_lt h1,rem_lt h2⟩

theorem level_excess (j : Child (r248Arity o)) (i b e : Bool) (n r : TreeN) (l : F)
    (hr : num r=num n+l) (h : pre i b e n<l ∧ l<post i b e n) :
    𝟘<excess i e (ActualIntervals.block b n) ∧
    excess i e (ActualIntervals.block b n)=post i b e n+ -l := by
  have h':=(mark_level j i b e n r l hr).1 h
  have t:=crossing_excess j i e (ActualIntervals.block b n) r h'.1 h'.2
  refine ⟨(excess_pos_iff j i e _).2 t.1,?_⟩
  rw [t.2,post_spec j i b e n,hr,neg_add,add_add_add_comm,add_neg_cancel,zero_add]

def inner (i b e : Bool) (n : TreeN) (l μ : F) : Prop :=
    pre i b e n<l ∧ l<post i b e n ∧ post i b e n+ -l<μ

def outer (i b e : Bool) (n : TreeN) (l μ : F) : Prop :=
    pre i b e n<l ∧ l<post i b e n ∧ post i b e n+ -l≤μ

theorem window_bands (j : Child (r248Arity o)) (K G : Quad) (m : TreeN)
    (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (i b e : Bool) (n : TreeN) :
    let μ:=cutoff p g K G m hk hg
    let k:=ActualIntervals.block b n
    ((inner i b e n 𝟘 μ ∨ inner i b e n 𝟙 μ) → waiting p g (eval K) (eval G) (excess i e) m k) ∧
    (waiting p g (eval K) (eval G) (excess i e) m k → outer i b e n 𝟘 μ ∨ outer i b e n 𝟙 μ) := by
  let μ:=cutoff p g K G m hk hg
  let k:=ActualIntervals.block b n
  have hW:=excess_cutoff p g K G m hk hg i e k
  have lower : ∀ l : F, ∀ r : TreeN, num r=num n+l → inner i b e n l μ →
      waiting p g (eval K) (eval G) (excess i e) m k := by
    intro l r hr h
    have v:=level_excess j i b e n r l hr ⟨h.1,h.2.1⟩
    exact hW.1 ⟨v.1,by rw [v.2]; exact h.2.2⟩
  constructor
  · intro h
    rcases h with ht|ht
    · exact lower 𝟘 n (add_zero _).symm ht
    · exact lower 𝟙 (s n) (next_num n) ht
  · intro h
    have v:=hW.2 h
    have hs: starts i e k=true := (excess_pos_iff j i e k).1 v.1
    have upper : ∀ l : F, ∀ r : TreeN, num r=num n+l →
        before i e k<num r → num r<eval (input i e k) → outer i b e n l μ := by
      intro l r hr ha hb
      have u := (mark_level j i b e n r l hr).2 ⟨ha,hb⟩
      have z:=level_excess j i b e n r l hr u
      exact ⟨u.1,u.2,by rw [← z.2]; exact v.2⟩
    rcases (two_levels j i b e n).1 hs with a|a
    · exact Or.inl (upper 𝟘 n (add_zero _).symm a.1 a.2.1)
    · exact Or.inr (upper 𝟙 (s n) (next_num n) a.1 a.2.1)

theorem levels_disjoint (j : Child (r248Arity o)) (i b e : Bool) (n : TreeN)
    (h0 : pre i b e n<𝟘 ∧ 𝟘<post i b e n)
    (h1 : pre i b e n<𝟙 ∧ 𝟙<post i b e n) : False := by
  have v0:=level_excess j i b e n n 𝟘 (add_zero _).symm h0
  have v1:=level_excess j i b e n (s n) 𝟙 (next_num n) h1
  have eq:=v0.2.symm.trans v1.2
  rw [neg_zero,add_zero] at eq
  have he:=congrArg (fun z : F => z+ -(post i b e n)) eq
  rw [add_neg_cancel,add_right_comm,add_neg_cancel,zero_add] at he
  have hf:=congrArg (fun z : F => z+𝟙) he
  rw [zero_add,neg_add_cancel] at hf
  have hz : (𝟘:F)<𝟙 := TreeR.zero_lt_one
  have hP : ((𝟘:F)<𝟙) = ((𝟘:F)<𝟘) := congrArg (fun x : F => (𝟘:F)<x) hf
  have hb : (𝟘:F)<𝟘 := Eq.mp hP hz
  exact TreeR.lt_irrefl _ hb

end CNNA.PaperEWaiting.LevelBands
