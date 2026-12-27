import Phase3_0271.D3ProfileBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit CNNA.IntrinsicCounter
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.EarlyProfile
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualCross
open CNNA.PaperEWaiting.ProfileBounds CNNA.PaperELag

namespace CNNA.PaperEWaiting.ThresholdPartition

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

private theorem count_bit (r a : Quad) : (countStep r a).1=o ∨ (countStep r a).1=u := by
  unfold countStep
  letI := decideGEOne (qadd r a)
  by_cases h : 𝟙≤eval (qadd r a)
  · rw [ite_eq_left h]; exact Or.inr rfl
  · rw [ite_eq_right h]; exact Or.inl rfl

theorem step_bit (i e : Bool) (k : TreeN) : (stepAt i e k).1=o ∨ (stepAt i e k).1=u := by
  cases e
  · exact count_bit (Substep.first (feed i) k).2 (portion lateQ (feed i k))
  · exact count_bit (run 𝟘 (feed i) k).2 (portion earlyQ (feed i k))

private theorem started_step (i e : Bool) (k : TreeN) (h : starts i e k=true) : (stepAt i e k).1=u := by
  rcases step_bit i e k with z|z
  · unfold starts at h
    rw [z] at h
    cases h
  · exact z

private theorem step_starts (i e : Bool) (k : TreeN) (h : (stepAt i e k).1=u) : starts i e k=true := by rw [starts,h]; rfl

theorem exact_start_level (j : Child (r248Arity o)) (i e : Bool) (k : TreeN) :
    starts i e k=true ↔ ∃ r : TreeN,
      before i e k<num r ∧ num r<eval (input i e k) ∧
      excess i e k=eval (input i e k)+ -num r := by
  constructor
  · intro h
    let m := (beforeBook i e k).1
    let r := (book i e k).1
    have hd := count_delta j i e k
    rw [started_step i e k h,TreeN.add_one] at hd
    change r=s m at hd
    have hpre := before_spec i e k
    have hafter := after_spec i e k
    have hpr := TreeR.add_lt_add_right (num m) hpre.2.2
    have hpre1 := hpre.1
    change num m + eval (beforeBook i e k).2 = _ at hpre1
    rw [add_comm (eval (beforeBook i e k).2),hpre1,add_comm 𝟙,← next_num,← hd] at hpr
    have hint := contact_interior j i e k
    have ha := TreeR.add_lt_add_right (num r) hint.1
    have hafter1:=hafter.1
    change num r+eval (book i e k).2=eval (input i e k) at hafter1
    rw [zero_add,add_comm (eval (book i e k).2),hafter1] at ha
    have heq := congrArg (fun x : F => x+ -num r) hafter1
    rw [add_right_comm,add_neg_cancel,zero_add] at heq
    refine ⟨r,hpr,ha,?_⟩
    unfold excess excessQ
    rw [ite_eq_left h]
    exact heq
  · rintro ⟨r,hpr,ha,_⟩
    let m := (beforeBook i e k).1
    let n := (book i e k).1
    have hp := paid (before_spec i e k)
    have hafter := paid (after_spec i e k)
    have hmn : TreeN.PathLT m r := by
      rcases TreeN.le_or_lt r m with z|z
      · have t : num r≤num m := (TreeR.natR_le_iff r m).1 z
        exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans t hp.1) hpr)
      · exact z
    have hnr := hafter.2 r (TreeR.le_of_lt ha)
    change TreeN.PathLE r n at hnr
    have he := count_delta j i e k
    rcases step_bit i e k with z|z
    · rw [z,TreeN.add_zero] at he
      change n=m at he
      rw [he] at hnr
      exact False.elim (TreeN.not_lt_of_le hnr hmn)
    · exact step_starts i e k z

private theorem actual_prior_profile (j : Child (r248Arity o)) (i p e : Bool) (n : TreeN) :
    let k:=ActualIntervals.block p n
    before i e k = num n+profile i (parity p) (if e then 𝟘 else earlyQ) (phaseX k) (phaseY k) := by
  cases e
  · let k := ActualIntervals.block p n
    change eval (input i true k)=num n+profile i (parity p) earlyQ (phaseX k) (phaseY k)
    have h:=parity_contact j i p true n
    change eval (input i true k)=num n+profile i (parity p) earlyQ (phaseX k) (phaseY k) at h
    exact h
  · let k := ActualIntervals.block p n
    change eval (weightPrefix (feed i) k)=num n+profile i (parity p) 𝟘 (phaseX k) (phaseY k)
    exact previous_profile j i p n

private theorem actual_bounds (j : Child (r248Arity o)) (i p e : Bool) (n : TreeN) :
    let k:=ActualIntervals.block p n
    num n+ -𝟙<before i e k ∧ eval (input i e k)<num n+(𝟙+𝟙) := by
  let k:=ActualIntervals.block p n
  have hn := phase_unit_actual j k
  have hb : 𝟘≤(if e then (𝟘:Q) else earlyQ) ∧ (if e then (𝟘:Q) else earlyQ)≤𝟙 := by
    cases e
    · exact ⟨TOField.le_of_lt splitQ_pos.1,TOField.le_of_lt early_upper⟩
    · exact ⟨TOField.le_refl _,TOField.le_of_lt TOField.zero_lt_one⟩
  have ha : 𝟘≤share e ∧ share e≤𝟙 := by
    cases e
    · exact ⟨TOField.le_of_lt TOField.zero_lt_one,TOField.le_refl _⟩
    · exact ⟨TOField.le_of_lt splitQ_pos.1,TOField.le_of_lt early_upper⟩
  have h1 := (profile_range i p _ hb.1 hb.2 _ _ hn).1
  have h2 := (profile_range i p _ ha.1 ha.2 _ _ hn).2
  have eq := actual_prior_profile j i p e n
  have eq' := parity_contact j i p e n
  change before i e k = _ at eq
  have hlow := TreeR.add_lt_add_right (num n) h1
  rw [add_comm (-𝟙),add_comm (profile i (parity p) (if e then 𝟘 else earlyQ) (phaseX k) (phaseY k)),← eq] at hlow
  have v := TreeR.add_lt_add_right (num n) h2
  rw [add_comm (profile i (parity p) (share e) (phaseX k) (phaseY k)),add_comm (𝟙+𝟙),← eq'] at v
  exact ⟨hlow,v⟩

theorem two_levels (j : Child (r248Arity o)) (i p e : Bool) (n : TreeN) :
    let k:=ActualIntervals.block p n
    starts i e k=true ↔
      (before i e k<num n ∧ num n<eval (input i e k) ∧ excess i e k=eval (input i e k)+ -num n) ∨
      (before i e k<num (s n) ∧ num (s n)<eval (input i e k) ∧ excess i e k=eval (input i e k)+ -num (s n)) := by
  let k:=ActualIntervals.block p n
  change starts i e k=true ↔ (before i e k<num n ∧ num n<eval (input i e k) ∧ excess i e k=eval (input i e k)+ -num n) ∨ (before i e k<num (s n) ∧ num (s n)<eval (input i e k) ∧ excess i e k=eval (input i e k)+ -num (s n))
  rw [exact_start_level j i e k]
  constructor
  · rintro ⟨r,hb,ha,hr⟩
    obtain ⟨hl,hu⟩ := actual_bounds j i p e n
    have hlow := TreeR.lt_trans hl hb
    have hhigh := TreeR.lt_trans ha hu
    have hn : TreeN.PathLE n r := by
      apply TreeN.le_of_not_lt
      intro z
      have t : num (s r)≤num n := (TreeR.natR_le_iff (s r) n).1 (TreeN.succ_le_of_lt z)
      rw [next_num] at t
      have w := TreeR.add_le_add_right (-𝟙) t
      rw [add_assoc,add_neg_cancel,add_zero] at w
      exact TreeR.not_lt_of_le w hlow
    have hrn : TreeN.PathLE r (s n) := by
      apply TreeN.le_of_not_lt
      intro z
      have t : num (s (s n))≤num r := (TreeR.natR_le_iff (s (s n)) r).1 (TreeN.succ_le_of_lt z)
      rw [next_num,next_num,add_assoc] at t
      exact TreeR.not_lt_of_le t hhigh
    rcases TreeN.eq_or_lt_of_le hn with z|z
    · subst r; exact Or.inl ⟨hb,ha,hr⟩
    · have eq := TreeN.le_antisymm hrn (TreeN.succ_le_of_lt z)
      subst r
      exact Or.inr ⟨hb,ha,hr⟩
  · rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · exact ⟨n,a,b,c⟩
    · exact ⟨s n,a,b,c⟩

theorem crossing_excess (j : Child (r248Arity o)) (i e : Bool) (k r : TreeN)
    (hpr : before i e k<num r) (ha : num r<eval (input i e k)) :
    starts i e k=true ∧ excess i e k=eval (input i e k)+ -num r := by
  let m := (beforeBook i e k).1
  let n := (book i e k).1
  have hp := paid (before_spec i e k)
  have hafter := paid (after_spec i e k)
  have hmn : TreeN.PathLT m r := by
    rcases TreeN.le_or_lt r m with z|z
    · have t : num r≤num m := (TreeR.natR_le_iff r m).1 z
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans t hp.1) hpr)
    · exact z
  have hnr := hafter.2 r (TreeR.le_of_lt ha)
  change TreeN.PathLE r n at hnr
  have he := count_delta j i e k
  rcases step_bit i e k with z|z
  · rw [z,TreeN.add_zero] at he
    change n=m at he
    rw [he] at hnr
    exact False.elim (TreeN.not_lt_of_le hnr hmn)
  · have hs := step_starts i e k z
    rw [z,TreeN.add_one] at he
    change n=s m at he
    have hh : n=r := TreeN.le_antisymm (he.symm ▸ TreeN.succ_le_of_lt hmn) hnr
    have hafter1:=(after_spec i e k).1
    change num n+eval (book i e k).2=eval (input i e k) at hafter1
    rw [hh] at hafter1
    have heq:=congrArg (fun x : F => x+ -num r) hafter1
    rw [add_right_comm,add_neg_cancel,zero_add] at heq
    refine ⟨hs,?_⟩
    unfold excess excessQ
    rw [ite_eq_left hs]
    exact heq

open CNNA.PaperEWaiting CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration

variable (p : OmegaNode o) (g : FFLateralSite)

def waits_at (i e : Bool) (κ G : F) (m k r : TreeN) : Prop :=
    before i e k<num r ∧ num r<eval (input i e k) ∧
      lamp p g (orbit p g κ (start_cell p g (G*(eval (input i e k)+ -num r))) m)<𝟙

theorem waiting_two_levels (j : Child (r248Arity o)) (i b e : Bool) (κ G : F) (m n : TreeN) :
    let k := ActualIntervals.block b n
    waiting p g κ G (excess i e) m k ↔ waits_at p g i e κ G m k n ∨ waits_at p g i e κ G m k (s n) := by
  let k:=ActualIntervals.block b n
  change waiting p g κ G (excess i e) m k ↔ waits_at p g i e κ G m k n ∨ waits_at p g i e κ G m k (s n)
  constructor
  · intro h
    have hs := (excess_pos_iff j i e k).1 h.1
    rcases (two_levels j i b e n).1 hs with a|a
    · left
      refine ⟨a.1,a.2.1,?_⟩
      rw [← a.2.2]
      exact h.2
    · right
      refine ⟨a.1,a.2.1,?_⟩
      rw [← a.2.2]
      exact h.2
  · rintro (a|a)
    · have h := crossing_excess j i e k n a.1 a.2.1
      refine ⟨(excess_pos_iff j i e k).2 h.1,?_⟩
      rw [h.2]
      exact a.2.2
    · have h := crossing_excess j i e k (s n) a.1 a.2.1
      refine ⟨(excess_pos_iff j i e k).2 h.1,?_⟩
      rw [h.2]
      exact a.2.2

def profile_wait (i b e : Bool) (κ G : F) (m n : TreeN) (l : F) : Prop :=
    let k:=ActualIntervals.block b n
    let α:=profile i (parity b) (if e then 𝟘 else earlyQ) (phaseX k) (phaseY k)
    let β:=profile i (parity b) (share e) (phaseX k) (phaseY k)
    α<l ∧ l<β ∧ lamp p g (orbit p g κ (start_cell p g (G*(β+ -l))) m)<𝟙

theorem waits_profile (j : Child (r248Arity o)) (i b e : Bool) (κ G : F) (m n r : TreeN) (l : F)
    (hr : num r=num n+l) : waits_at p g i e κ G m (ActualIntervals.block b n) r ↔ profile_wait p g i b e κ G m n l := by
  let k:=ActualIntervals.block b n
  let α:=profile i (parity b) (if e then 𝟘 else earlyQ) (phaseX k) (phaseY k)
  let β:=profile i (parity b) (share e) (phaseX k) (phaseY k)
  have hp := actual_prior_profile j i b e n
  have hq := parity_contact j i b e n
  change before i e k=num n+α at hp
  change eval (input i e k)=num n+β at hq
  have heq : eval (input i e k)+ -num r=β+ -l := by
    rw [hq,hr,neg_add,add_add_add_comm,add_neg_cancel,zero_add]
  unfold waits_at profile_wait
  dsimp only
  change before i e k<num r ∧ num r<eval (input i e k) ∧ _ ↔ α<l ∧ l<β ∧ _
  rw [heq,hp,hq,hr]
  constructor
  · intro h
    have h1:=h.1
    have h2:=h.2.1
    rw [add_comm (num n) α,add_comm (num n) l] at h1
    rw [add_comm (num n) l,add_comm (num n) β] at h2
    exact ⟨rem_lt h1,rem_lt h2,h.2.2⟩
  · intro h
    have h1:=TreeR.add_lt_add_right (num n) h.1
    have h2:=TreeR.add_lt_add_right (num n) h.2.1
    rw [add_comm α,add_comm l] at h1
    rw [add_comm l,add_comm β] at h2
    exact ⟨h1,h2,h.2.2⟩

theorem waiting_profile_partition (j : Child (r248Arity o)) (i b e : Bool) (κ G : F) (m n : TreeN) :
    waiting p g κ G (excess i e) m (ActualIntervals.block b n) ↔
      profile_wait p g i b e κ G m n 𝟘 ∨ profile_wait p g i b e κ G m n 𝟙 := by
  have h := waiting_two_levels p g j i b e κ G m n
  change waiting p g κ G (excess i e) m (ActualIntervals.block b n) ↔ waits_at p g i e κ G m (ActualIntervals.block b n) n ∨ waits_at p g i e κ G m (ActualIntervals.block b n) (s n) at h
  rw [h]
  exact or_congr (waits_profile p g j i b e κ G m n n 𝟘 (add_zero _).symm)
    (waits_profile p g j i b e κ G m n (s n) 𝟙 (next_num n))

end CNNA.PaperEWaiting.ThresholdPartition
