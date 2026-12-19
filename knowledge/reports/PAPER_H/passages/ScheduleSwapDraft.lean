import WordBoundDraft
import GridCommuteDraft

open ListOps

namespace LocalStar.Rootless.ScheduleSwap

variable {L X : Type}

def Valid (R : L → L → Prop) : List L → Prop
  | [] => True
  | a :: w => (∀ b, InL b w → b ≠ a ∧ ¬ R a b) ∧ Valid R w

def Same (w v : List L) : Prop :=
  ∀ a, InL a w ↔ InL a v

def execute (A : L → X → X) : List L → X → X
  | [], x => x
  | a :: w, x => A a (execute A w x)

def Compatible (R : L → L → Prop) (A : L → X → X) : Prop :=
  ∀ a b, a ≠ b → ¬ R a b → ¬ R b a → ∀ x, A a (A b x) = A b (A a x)

def UniqueOutput (R : L → L → Prop) (A : L → X → X) : Prop :=
  ∀ w v, Valid R w → Valid R v → Same w v → ∀ x, execute A w x = execute A v x

variable {R : L → L → Prop} {A : L → X → X}

theorem extract_last (hc : Compatible R A) (a : L) (v : List L)
    (hv : Valid R v) (ha : InL a v)
    (hm : ∀ b, InL b v → b ≠ a → ¬ R a b) :
    ∃ t, Valid R t ∧ (∀ b, InL b t ↔ InL b v ∧ b ≠ a) ∧
      ∀ x, execute A v x = A a (execute A t x) := by
  induction v with
  | nil => exact ha.elim
  | cons c v ih =>
    obtain ⟨hl,ht⟩ := hv
    cases ha with
    | inl e =>
      subst c
      refine ⟨v,ht,?_,fun _ => rfl⟩
      intro b
      constructor
      · intro hb
        exact ⟨Or.inr hb,(hl b hb).1⟩
      · rintro ⟨hb,hne⟩
        cases hb with
        | inl e => exact (hne e).elim
        | inr hb => exact hb
    | inr ha =>
      obtain ⟨t,vt,mt,et⟩ :=
        ih ht ha (fun b hb => hm b (Or.inr hb))
      have hca := hl a ha
      have hac := hm c (Or.inl rfl) (Ne.symm hca.1)
      refine ⟨c :: t,⟨fun b hb => hl b ((mt b).mp hb).1,vt⟩,?_,?_⟩
      · intro b
        constructor
        · intro hb
          cases hb with
          | inl e =>
            subst b
            exact ⟨Or.inl rfl,Ne.symm hca.1⟩
          | inr hb =>
            obtain ⟨h,hne⟩ := (mt b).mp hb
            exact ⟨Or.inr h,hne⟩
        · rintro ⟨hb,hne⟩
          cases hb with
          | inl e => exact Or.inl e
          | inr h => exact Or.inr ((mt b).mpr ⟨h,hne⟩)
      · intro x
        rw [execute,et,execute]
        exact (hc a c hca.1 hac hca.2 _).symm

theorem extensions (hc : Compatible R A) : UniqueOutput R A := by
  intro w
  induction w with
  | nil =>
    intro v _ _ hs x
    cases v with
    | nil => rfl
    | cons c v => exact ((hs c).mpr (Or.inl rfl)).elim
  | cons a w ih =>
    intro v hw hv hs x
    obtain ⟨hl,ht⟩ := hw
    have hm : ∀ b, InL b v → b ≠ a → ¬ R a b := by
      intro b hb hne
      cases (hs b).mpr hb with
      | inl e => exact (hne e).elim
      | inr h => exact (hl b h).2
    obtain ⟨t,vt,mt,et⟩ := extract_last hc a v hv ((hs a).mp (Or.inl rfl)) hm
    have st : Same w t := by
      intro b
      constructor
      · intro hb
        exact (mt b).mpr ⟨(hs b).mp (Or.inr hb),(hl b hb).1⟩
      · intro hb
        obtain ⟨h,hne⟩ := (mt b).mp hb
        cases (hs b).mpr h with
        | inl e => exact (hne e).elim
        | inr h => exact h
    rw [execute,et,ih t ht vt st x]

theorem two_valid {a b : L} (hne : a ≠ b) (h : ¬ R a b) : Valid R [a,b] := by
  refine ⟨?_,⟨fun _ h => h.elim,True.intro⟩⟩
  intro c hc
  cases hc with
  | inl e =>
    subst c
    exact ⟨Ne.symm hne,h⟩
  | inr h => exact h.elim

theorem swap_support (a b : L) : Same [a,b] [b,a] := by
  intro c
  change (c = a ∨ c = b ∨ False) ↔ (c = b ∨ c = a ∨ False)
  constructor
  · intro h
    exact h.elim (fun h => Or.inr (Or.inl h))
      (fun r => r.elim Or.inl False.elim)
  · intro h
    exact h.elim (fun h => Or.inr (Or.inl h))
      (fun r => r.elim Or.inl False.elim)

theorem exact_test : UniqueOutput R A ↔ Compatible R A := by
  constructor
  · intro h a b hne hab hba x
    exact h [a,b] [b,a] (two_valid hne hab) (two_valid (Ne.symm hne) hba)
      (swap_support a b) x
  · exact extensions

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion

def applyLetter (p : N) (j : WordBound.Letter) : H p → H p :=
  OtherRoot.move p j.1 j.2.1 j.2.2

theorem run_map (p : N) (label : L → WordBound.Letter) (w : List L) (x : H p) :
    WordBound.run p (mapL label w) x =
      execute (fun j => applyLetter p (label j)) w x := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [mapL,WordBound.run,ih]
    rfl

theorem run_equal (p : N) (label : L → WordBound.Letter)
    (hc : Compatible R (fun j => applyLetter p (label j)))
    (w v : List L) (hw : Valid R w) (hv : Valid R v) (hs : Same w v) (x : H p) :
    WordBound.run p (mapL label w) x = WordBound.run p (mapL label v) x := by
  rw [run_map,run_map]
  exact extensions hc w v hw hv hs x

abbrev Event := N × TreeN

def grid (a b : Event) : Prop :=
  OmegaInCone o a.1 b.1 ∧ TreeN.PathLE a.2 b.2

def letter (a : Event) : WordBound.Letter :=
  (a.1,a.2,TreeN.succ a.2)

def action (p : N) (a : Event) : H p → H p :=
  applyLetter p (letter a)

theorem grid_compatibility (p : N) : Compatible grid (action p) := by
  rintro ⟨u,n⟩ ⟨v,r⟩ _ hab hba x
  rcases TreeN.lt_or_eq_or_gt n r with h | h | h
  · exact (GridCommute.commute p v u r n
      (fun hcone => hab ⟨hcone,TreeN.le_of_lt h⟩) h x).symm
  · subst r
    exact GridCommute.disjoint p u v n (TreeN.succ n) n (TreeN.succ n)
      (fun hcone => hba ⟨hcone,TreeN.le_refl n⟩)
      (fun hcone => hab ⟨hcone,TreeN.le_refl n⟩) x
  · exact GridCommute.commute p u v n r
      (fun hcone => hba ⟨hcone,TreeN.le_of_lt h⟩) h x

theorem grid_equal (p : N) (w v : List Event)
    (hw : Valid grid w) (hv : Valid grid v) (hs : Same w v) (x : H p) :
    WordBound.run p (mapL letter w) x = WordBound.run p (mapL letter v) x :=
  run_equal p letter (grid_compatibility p) w v hw hv hs x

def Relevant (a : N) (j : Event) := OmegaInCone o j.1 a

theorem subword (a : N) (w : List Event) (hw : Valid grid w) :
    ∃ r d, Valid grid r ∧ Valid grid d ∧
      (∀ j, InL j r ↔ InL j w ∧ Relevant a j) ∧
      (∀ j, InL j d ↔ InL j w ∧ ¬ Relevant a j) := by
  induction w with
  | nil =>
    exact ⟨[],[],True.intro,True.intro,fun _ => ⟨fun h => h.elim,And.left⟩,
      fun _ => ⟨fun h => h.elim,And.left⟩⟩
  | cons i w ih =>
    obtain ⟨h,j⟩ := hw
    obtain ⟨r,d,hr,hd,s,t⟩ := ih j
    letI : Decidable (Relevant a i) := omegaConeDecidable i.1 a
    by_cases hi : Relevant a i
    · refine ⟨i :: r,d,⟨fun k hk => h k ((s k).mp hk).1,hr⟩,hd,?_,?_⟩
      · intro k
        constructor
        · intro hk
          cases hk with
          | inl e =>
            subst k
            exact ⟨Or.inl rfl,hi⟩
          | inr hk =>
            obtain ⟨u,v⟩ := (s k).mp hk
            exact ⟨Or.inr u,v⟩
        · rintro ⟨hk,g⟩
          cases hk with
          | inl e => exact Or.inl e
          | inr hk => exact Or.inr ((s k).mpr ⟨hk,g⟩)
      · intro k
        rw [t]
        constructor
        · exact fun ⟨u,v⟩ => ⟨Or.inr u,v⟩
        · rintro ⟨hk,g⟩
          cases hk with
          | inl e =>
            subst k
            exact (g hi).elim
          | inr hk => exact ⟨hk,g⟩
    · refine ⟨r,i :: d,hr,⟨fun k hk => h k ((t k).mp hk).1,hd⟩,?_,?_⟩
      · intro k
        rw [s]
        constructor
        · exact fun ⟨u,v⟩ => ⟨Or.inr u,v⟩
        · rintro ⟨hk,g⟩
          cases hk with
          | inl e =>
            subst k
            exact (hi g).elim
          | inr hk => exact ⟨hk,g⟩
      · intro k
        constructor
        · intro hk
          cases hk with
          | inl e =>
            subst k
            exact ⟨Or.inl rfl,hi⟩
          | inr hk =>
            obtain ⟨u,v⟩ := (t k).mp hk
            exact ⟨Or.inr u,v⟩
        · rintro ⟨hk,g⟩
          cases hk with
          | inl e => exact Or.inl e
          | inr hk => exact Or.inr ((t k).mpr ⟨hk,g⟩)

theorem join_mem (b : L) (d r : List L) :
    InL b (appL d r) ↔ InL b d ∨ InL b r := by
  constructor
  · induction d with
    | nil => exact Or.inr
    | cons a d ih =>
      intro hb
      cases hb with
      | inl e => exact Or.inl (Or.inl e)
      | inr hb => exact (ih hb).elim (fun h => Or.inl (Or.inr h)) Or.inr
  · exact fun h => h.elim (inL_appL_left r) (inL_appL_right d)

theorem join_valid (d r : List L) (hd : Valid R d) (hr : Valid R r)
    (h : ∀ i, InL i d → ∀ j, InL j r → j ≠ i ∧ ¬ R i j) :
    Valid R (appL d r) := by
  induction d with
  | nil => exact hr
  | cons i d ih =>
    obtain ⟨hi,ht⟩ := hd
    refine ⟨?_,ih ht (fun k hk => h k (Or.inr hk))⟩
    intro j hj
    exact ((join_mem j d r).mp hj).elim (hi j) (h i (Or.inl rfl) j)

theorem outside (p a : N) (c : TreeN) (d r : List Event) (x : H p)
    (h : ∀ j, InL j d → ¬ Relevant a j) :
    r164EdgeCoord p (execute (action p) (appL d r) x) (a,c) =
    r164EdgeCoord p (execute (action p) r x) (a,c) := by
  induction d with
  | nil => rfl
  | cons j d ih =>
    have hf : action p j (r163EdgeUnit p (a,c)) = r163EdgeUnit p (a,c) := by
      unfold action applyLetter letter OtherRoot.move
      rw [RootLayer.rebase_unit,OtherRoot.outside_fixed _ _ _ _ _ (h j (Or.inl rfl)),
        RootLayer.rebase_unit]
    have he := OtherRoot.move_pair p j.1 j.2 (TreeN.succ j.2)
      (execute (action p) (appL d r) x) (r163EdgeUnit p (a,c))
    change omegaHaarCompletion_pair p (action p j (execute (action p) (appL d r) x))
      (action p j (r163EdgeUnit p (a,c))) = _ at he
    rw [hf] at he
    exact he.trans (ih (fun k hk => h k (Or.inr hk)))

theorem restrict_read (p a : N) (c : TreeN) (w : List Event)
    (hw : Valid grid w) (x : H p) :
    ∃ r, Valid grid r ∧ (∀ j, InL j r ↔ InL j w ∧ Relevant a j) ∧
      r164EdgeCoord p (WordBound.run p (mapL letter w) x) (a,c) =
      r164EdgeCoord p (WordBound.run p (mapL letter r) x) (a,c) := by
  obtain ⟨r,d,hr,hd,s,t⟩ := subword a w hw
  have hv : Valid grid (appL d r) := by
    apply join_valid d r hd hr
    intro i hi j hj
    have hu := ((t i).mp hi).2
    have hh := ((s j).mp hj).2
    refine ⟨fun e => hu (e ▸ hh),?_⟩
    exact fun h => hu (omegaConfluentCone_trans i.1 j.1 a h.1 hh)
  have he : Same w (appL d r) := by
    intro j
    rw [join_mem,s,t]
    constructor
    · intro hj
      letI : Decidable (Relevant a j) := omegaConeDecidable j.1 a
      by_cases h : Relevant a j
      · exact Or.inr ⟨hj,h⟩
      · exact Or.inl ⟨hj,h⟩
    · exact fun h => h.elim And.left And.left
  refine ⟨r,hr,s,?_⟩
  rw [grid_equal p w _ hw hv he x,run_map,run_map]
  exact outside p a c d r x (fun j hj => ((t j).mp hj).2)

theorem local_read (p a : N) (c : TreeN) (w v : List Event)
    (hw : Valid grid w) (hv : Valid grid v)
    (hs : ∀ j, Relevant a j → (InL j w ↔ InL j v)) (x : H p) :
    r164EdgeCoord p (WordBound.run p (mapL letter w) x) (a,c) =
    r164EdgeCoord p (WordBound.run p (mapL letter v) x) (a,c) := by
  obtain ⟨r,hr,s,h⟩ := restrict_read p a c w hw x
  obtain ⟨t,ht,u,g⟩ := restrict_read p a c v hv x
  have he : Same r t := by
    intro j
    rw [s,u]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨(hs j h₂).mp h₁,h₂⟩,
      fun ⟨h₁,h₂⟩ => ⟨(hs j h₂).mpr h₁,h₂⟩⟩
  rw [h,g,grid_equal p r t hr ht he x]

end LocalStar.Rootless.ScheduleSwap
