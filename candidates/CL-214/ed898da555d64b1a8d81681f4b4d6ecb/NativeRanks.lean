import TreeNumbers.PathOrder

namespace LocalStar.Rootless.NativeRanks

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "d" => TreeN.two
local infix:50 " ≺ " => TreeN.PathLT
local infix:50 " ≼ " => TreeN.PathLE

abbrev Bins := TreeN → TreeN
abbrev Select := TreeN → Bins → TreeN

def Ordered (f : Bins) : Prop := ∀ i j, i ≼ j → f i ≼ f j

def Sound (w : Select) : Prop :=
    ∀ n, o ≺ n → ∀ f, Ordered f → ∃ i, i ≺ n ∧ w n f = f i

def Commutes (w : Select) : Prop :=
    ∀ n, o ≺ n → ∀ f, Ordered f → ∀ g, Ordered g → w n (g ∘ f) = g (w n f)

def AtRank (w : Select) (k : TreeN → TreeN) : Prop :=
    ∀ n, o ≺ n → k n ≺ n ∧ ∀ f, Ordered f → w n f = f (k n)

theorem ordered_id : Ordered id := fun _ _ h => h

theorem ordered_comp {f g : Bins} (hf : Ordered f) (hg : Ordered g) :
    Ordered (g ∘ f) := fun i j h => hg _ _ (hf i j h)

theorem rank_classification (w : Select) :
    Sound w ∧ Commutes w ↔ AtRank w (fun n => w n id) := by
    constructor
    · rintro ⟨hs,hc⟩ n hn
      obtain ⟨i,hi,he⟩ := hs n hn id ordered_id
      change w n id = i at he
      exact ⟨by change w n id ≺ n; rw [he]; exact hi,fun f hf => hc n hn id ordered_id f hf⟩
    · intro h
      constructor
      · intro n hn f hf
        exact ⟨w n id,(h n hn).1,(h n hn).2 f hf⟩
      · intro n hn f hf g hg
        rw [(h n hn).2 (g ∘ f) (ordered_comp hf hg),(h n hn).2 f hf]
        rfl

theorem rank_rule {k : TreeN → TreeN} (hk : ∀ n, o ≺ n → k n ≺ n) :
    Sound (fun n f => f (k n)) ∧ Commutes (fun n f => f (k n)) :=
    (rank_classification _).mpr (fun n hn => ⟨hk n hn,fun _ _ => rfl⟩)

def Restart (w : Select) : Prop :=
    ∀ n, o ≺ n → ∀ f, Ordered f → ∀ a l, o ≺ l → a + l ≼ n →
    (∀ i, i ≺ n → f i = w n f → a ≼ i ∧ i ≺ a + l) →
    w n f = w l (fun i => f (a + i))

def prev : TreeN → TreeN
    | [] => o
    | _ :: k => k

theorem succ_prev {n : TreeN} (hn : o ≺ n) : s (prev n) = n := by
    obtain ⟨k,rfl⟩ := TreeN.pos_iff_succ hn
    rfl

theorem prev_lt {n : TreeN} (hn : o ≺ n) : prev n ≺ n :=
    TreeN.lt_of_succ_le (TreeN.le_of_lt_succ (by
        rw [succ_prev hn]
        exact TreeN.lt_succ_self _))

theorem bounded {i n : TreeN} (hn : o ≺ n) (hi : i ≺ n) : i ≼ prev n := by
    apply TreeN.le_of_lt_succ
    rwa [succ_prev hn]

theorem below_one {i : TreeN} (hi : i ≺ u) : i = o :=
    TreeN.le_antisymm (TreeN.le_of_lt_succ hi) (TreeN.zero_le i)

theorem below_two {i : TreeN} (hi : i ≺ d) : i = o ∨ i = u := by
    rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hi) with h|h
    · exact Or.inr h
    · exact Or.inl (below_one h)

theorem plus_two (i : TreeN) : i + d = s (s i) := by
    change i + s u = _
    rw [TreeN.add_succ,TreeN.add_one]

def First (w : Select) : Prop := ∀ n, o ≺ n → ∀ f, Ordered f → w n f = f o
def Last (w : Select) : Prop := ∀ n, o ≺ n → ∀ f, Ordered f → w n f = f (prev n)

theorem restart_classification {w : Select} (hw : Sound w ∧ Commutes w) :
    Restart w ↔ First w ∨ Last w := by
    have hr := (rank_classification w).mp hw
    have hd : o ≺ d := TreeN.zero_lt_succ _
    constructor
    · intro hs
      have hh (n a : TreeN) (hn : o ≺ n) (ha : s (s a) ≼ n)
          (hl : a ≼ w n id) (hu : w n id ≺ s (s a)) : w n id = a + w d id := by
          have he := hs n hn id ordered_id a d hd (by rwa [plus_two]) (by
              intro i _ hei
              change i = w n id at hei
              rw [hei,plus_two]
              exact ⟨hl,hu⟩)
          change w n id = w d (fun i => a + i) at he
          rw [(hr d hd).2 _ (fun _ _ h => TreeN.add_le_add_left a h)] at he
          exact he
      rcases below_two (show w d id ≺ d from (hr d hd).1) with h|h
      · left
        intro n hn f hf
        have hk : w n id ≺ n := (hr n hn).1
        have he : w n id = o := by
            rcases TreeN.eq_or_lt_of_le (TreeN.zero_le (w n id)) with hz | hz
            · exact hz.symm
            · let a := prev (w n id)
              have ha : s a = w n id := succ_prev hz
              have ha₁ : s (s a) ≼ n := by rw [ha]; exact TreeN.succ_le_of_lt hk
              have ha₂ : a ≼ w n id := TreeN.le_of_lt (prev_lt hz)
              have ha₃ : w n id ≺ s (s a) := by rw [ha]; exact TreeN.lt_succ_self _
              have he := hh n a hn ha₁ ha₂ ha₃
              rw [h,TreeN.add_zero] at he
              exact (TreeN.ne_of_lt (prev_lt hz) he.symm).elim
        exact ((hr n hn).2 f hf).trans (congrArg f he)
      · right
        intro n hn f hf
        have hk : w n id ≺ n := (hr n hn).1
        have he : w n id = prev n := by
            rcases TreeN.eq_or_lt_of_le (bounded hn hk) with hz | hz
            · exact hz
            · have h₁ : s (w n id) ≺ n := by
                  have ht := TreeN.lt_succ_of_le (TreeN.succ_le_of_lt hz)
                  rwa [succ_prev hn] at ht
              have he := hh n (w n id) hn (TreeN.succ_le_of_lt h₁) (TreeN.le_refl _)
                  (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))
              rw [h,TreeN.add_one] at he
              exact (TreeN.ne_of_lt (TreeN.lt_succ_self _) he).elim
        exact ((hr n hn).2 f hf).trans (congrArg f he)
    · rintro hl n hn f hf a l hlpos hlen hsub
      have ho : Ordered (fun i => f (a + i)) := fun i j h => hf _ _ (TreeN.add_le_add_left a h)
      rcases hl with h | h
      · have hb := hsub o hn (h n hn f hf).symm
        rw [h n hn f hf,h l hlpos _ ho,TreeN.add_zero]
        exact congrArg f (TreeN.le_antisymm (TreeN.zero_le _) hb.1)
      · have hb := hsub (prev n) (prev_lt hn) (h n hn f hf).symm
        have he := TreeN.succ_le_of_lt hb.2
        rw [succ_prev hn] at he
        have ha : a + l = n := TreeN.le_antisymm hlen he
        rw [h n hn f hf,h l hlpos _ ho]
        apply congrArg f
        apply TreeN.succ_injective
        rw [succ_prev hn,← TreeN.add_succ,succ_prev hlpos,ha]

def PrefixStable (w : Select) : Prop :=
    ∀ a n, o ≺ a → a ≼ n → ∀ f, Ordered f → w a f = w n f

theorem irrevocable_iff_first (w : Select) (hw : Sound w) :
    PrefixStable w ↔ First w := by
    constructor
    · intro hs n hn f hf
      have hu : o ≺ u := TreeN.zero_lt_succ _
      obtain ⟨i,hi,he⟩ := hw u hu f hf
      rw [← hs u n hu (TreeN.succ_le_of_lt hn) f hf,he,below_one hi]
    · intro h a n ha han f hf
      rw [h a ha f hf,h n (TreeN.lt_of_lt_of_le ha han) f hf]

def binary (c : TreeN) : Bins := fun i => if i ≺ c then o else u

theorem binary_ordered (c : TreeN) : Ordered (binary c) := by
    intro i j h
    unfold binary
    by_cases hi : i ≺ c
    · rw [ite_eq_left hi]
      exact TreeN.zero_le _
    · have hj : ¬ j ≺ c := fun hc => hi (TreeN.lt_of_le_of_lt h hc)
      rw [ite_eq_right hi,ite_eq_right hj]
      exact TreeN.le_refl _

theorem cumulative {w : Select} (hw : Sound w ∧ Commutes w)
    {n : TreeN} (hn : o ≺ n) (c : TreeN) :
    w n (binary c) = o ↔ w n id ≺ c := by
    have h : w n (binary c) = binary c (w n id) :=
        hw.2 n hn id ordered_id _ (binary_ordered c)
    rw [h,binary]
    by_cases hi : w n id ≺ c
    · rw [ite_eq_left hi]
      exact ⟨fun _ => hi,fun _ => rfl⟩
    · rw [ite_eq_right hi]
      exact ⟨fun he => (TreeN.succ_ne_zero _ he).elim,fun he => (hi he).elim⟩

def SameSupport (n m : TreeN) (f g : Bins) : Prop :=
    (∀ i, i ≺ n → ∃ j, j ≺ m ∧ f i = g j) ∧ (∀ j, j ≺ m → ∃ i, i ≺ n ∧ g j = f i)

def SupportOnly (w : Select) : Prop :=
    ∀ n m, o ≺ n → o ≺ m → ∀ f g, Ordered f → Ordered g →
    SameSupport n m f g → w n f = w m g

theorem two_support {n c : TreeN} (hc : o ≺ c) (hcn : c ≺ n) :
    SameSupport n d (binary c) id := by
    constructor
    · intro i _
      refine ⟨binary c i,?_,rfl⟩
      unfold binary
      split
      · exact TreeN.zero_lt_succ _
      · exact TreeN.lt_succ_self _
    · intro j hj
      change ∃ i, i ≺ n ∧ j = binary c i
      rcases below_two hj with h | h
      · exact ⟨o,TreeN.lt_trans hc hcn,by rw [h,binary,ite_eq_left hc]⟩
      · exact ⟨c,hcn,by rw [h,binary,ite_eq_right (TreeN.lt_irrefl _)]⟩

theorem support_classification {w : Select} (hw : Sound w ∧ Commutes w) :
    SupportOnly w ↔ First w ∨ Last w := by
    have hr := (rank_classification w).mp hw
    constructor
    · intro h
      have hh (n c : TreeN) (hn : o ≺ n) (hc : o ≺ c) (hcn : c ≺ n) :
          w d id = o ↔ w n id ≺ c := by
          rw [← h n d hn (TreeN.zero_lt_succ _) _ _ (binary_ordered c) ordered_id (two_support hc hcn)]
          exact cumulative hw hn c
      by_cases hs : w d id = o
      · left
        intro n hn f hf
        have hk : w n id ≺ n := (hr n hn).1
        have he : w n id = o := by
            rcases TreeN.eq_or_lt_of_le (TreeN.zero_le (w n id)) with hz | hz
            · exact hz.symm
            · exact (TreeN.lt_irrefl _ ((hh n _ hn hz hk).mp hs)).elim
        exact ((hr n hn).2 f hf).trans (congrArg f he)
      · right
        intro n hn f hf
        have hk : w n id ≺ n := (hr n hn).1
        have he : w n id = prev n := by
            rcases TreeN.eq_or_lt_of_le (bounded hn hk) with hz | hz
            · exact hz
            · have hp := TreeN.lt_of_le_of_lt (TreeN.zero_le _) hz
              exact (hs ((hh n _ hn hp (prev_lt hn)).mpr hz)).elim
        exact ((hr n hn).2 f hf).trans (congrArg f he)
    · intro h n m hn hm f g hf hg hs
      rcases h with h | h
      · rw [h n hn f hf,h m hm g hg]
        obtain ⟨j,_,hj⟩ := hs.1 o hn
        obtain ⟨i,_,hi⟩ := hs.2 o hm
        apply TreeN.le_antisymm
        · rw [hi]
          exact hf o i (TreeN.zero_le _)
        · rw [hj]
          exact hg o j (TreeN.zero_le _)
      · rw [h n hn f hf,h m hm g hg]
        obtain ⟨j,hjm,hj⟩ := hs.1 (prev n) (prev_lt hn)
        obtain ⟨i,hin,hi⟩ := hs.2 (prev m) (prev_lt hm)
        apply TreeN.le_antisymm
        · rw [hj]
          exact hg _ _ (bounded hm hjm)
        · rw [hi]
          exact hf _ _ (bounded hn hin)

end LocalStar.Rootless.NativeRanks
