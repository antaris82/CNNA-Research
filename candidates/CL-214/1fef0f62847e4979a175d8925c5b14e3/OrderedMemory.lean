namespace LocalStar.Rootless.OrderedMemory

abbrev Bins := Nat → Nat
abbrev Select := Nat → Bins → Nat

def Ordered (f : Bins) : Prop := ∀ i j, i ≤ j → f i ≤ f j

def Sound (w : Select) : Prop :=
    ∀ n, 0 < n → ∀ f, Ordered f → ∃ i, i < n ∧ w n f = f i

def Commutes (w : Select) : Prop :=
    ∀ n, 0 < n → ∀ f, Ordered f → ∀ g, Ordered g → w n (g ∘ f) = g (w n f)

def AtRank (w : Select) (k : Nat → Nat) : Prop :=
    ∀ n, 0 < n → k n < n ∧ ∀ f, Ordered f → w n f = f (k n)

theorem ordered_id : Ordered id := fun _ _ h => h

theorem ordered_comp {f g : Bins} (hf : Ordered f) (hg : Ordered g) :
    Ordered (g ∘ f) := fun i j h => hg _ _ (hf i j h)

theorem rank_classification (w : Select) :
    Sound w ∧ Commutes w ↔ AtRank w (fun n => w n id) := by
    constructor
    · rintro ⟨hs,hc⟩ n hn
      obtain ⟨i,hi,he⟩ := hs n hn id ordered_id
      change w n id = i at he
      exact ⟨by change w n id < n; rw [he]; exact hi,fun f hf => hc n hn id ordered_id f hf⟩
    · intro h
      constructor
      · intro n hn f hf
        exact ⟨w n id,(h n hn).1,(h n hn).2 f hf⟩
      · intro n hn f hf g hg
        rw [(h n hn).2 (g ∘ f) (ordered_comp hf hg),(h n hn).2 f hf]
        rfl

theorem rank_rule {k : Nat → Nat} (hk : ∀ n, 0 < n → k n < n) :
    Sound (fun n f => f (k n)) ∧ Commutes (fun n f => f (k n)) :=
    (rank_classification _).mpr (fun n hn => ⟨hk n hn,fun _ _ => rfl⟩)

def Restart (w : Select) : Prop :=
    ∀ n, 0 < n → ∀ f, Ordered f → ∀ a l, 0 < l → a + l ≤ n →
    (∀ i, i < n → f i = w n f → a ≤ i ∧ i < a + l) →
    w n f = w l (fun i => f (a + i))

def First (w : Select) : Prop := ∀ n, 0 < n → ∀ f, Ordered f → w n f = f 0
def Last (w : Select) : Prop := ∀ n, 0 < n → ∀ f, Ordered f → w n f = f (n - 1)

theorem restart_classification {w : Select} (hw : Sound w ∧ Commutes w) :
    Restart w ↔ First w ∨ Last w := by
    have hr := (rank_classification w).mp hw
    constructor
    · intro hs
      have hh (n a : Nat) (hn : 0 < n) (ha : a + 2 ≤ n) (hl : a ≤ w n id)
          (hu : w n id < a + 2) : w n id = a + w 2 id := by
          have h := hs n hn id ordered_id a 2 (by decide) ha (by
              intro i _ he
              change i = w n id at he
              rw [he]
              exact ⟨hl,hu⟩)
          change w n id = w 2 (fun i => a + i) at h
          rw [(hr 2 (by decide)).2 _ (fun _ _ h => Nat.add_le_add_left h a)] at h
          exact h
      by_cases h : w 2 id = 0
      · left
        intro n hn f hf
        have hk : w n id < n := (hr n hn).1
        have he : w n id = 0 := by
            by_cases hz : w n id = 0
            · exact hz
            · have := hh n (w n id - 1) hn (by omega) (by omega) (by omega)
              omega
        exact ((hr n hn).2 f hf).trans (congrArg f he)
      · right
        intro n hn f hf
        have hk : w n id < n := (hr n hn).1
        have he : w n id = n - 1 := by
            by_cases hz : w n id = n - 1
            · exact hz
            · have := hh n (w n id) hn (by omega) (by omega) (by omega)
              omega
        exact ((hr n hn).2 f hf).trans (congrArg f he)
    · rintro hl n hn f hf a l hlpos hlen hsub
      have ho : Ordered (fun i => f (a + i)) := fun i j h => hf _ _ (Nat.add_le_add_left h a)
      rcases hl with h | h
      · have hb := hsub 0 hn (h n hn f hf).symm
        rw [h n hn f hf,h l hlpos _ ho]
        exact congrArg f (show 0 = a + 0 by omega)
      · have hb := hsub (n-1) (by omega) (h n hn f hf).symm
        rw [h n hn f hf,h l hlpos _ ho]
        exact congrArg f (show n - 1 = a + (l - 1) by omega)

def PrefixStable (w : Select) : Prop :=
    ∀ a n, 0 < a → a ≤ n → ∀ f, Ordered f → w a f = w n f

theorem irrevocable_iff_first (w : Select) (hw : Sound w) :
    PrefixStable w ↔ First w := by
    constructor
    · intro hs n hn f hf
      obtain ⟨i,hi,he⟩ := hw 1 (by decide) f hf
      rw [← hs 1 n (by decide) hn f hf,he,show i = 0 by omega]
    · intro h a n ha han f hf
      rw [h a ha f hf,h n (by omega) f hf]

def ScaleInvariant (w : Select) : Prop :=
    ∀ n d, 0 < n → 0 < d → ∀ f, Ordered f → w (n*d) (fun i => f (i/d)) = w n f

theorem scaling_criterion {w : Select} (hw : Sound w ∧ Commutes w) :
    ScaleInvariant w ↔ ∀ n d, 0 < n → 0 < d → w (n*d) id / d = w n id := by
    have hr := (rank_classification w).mp hw
    have hdil (n d : Nat) (hn : 0 < n) (hd : 0 < d) (f : Bins) (hf : Ordered f) :
        w (n*d) (fun i => f (i/d)) = f (w (n*d) id / d) :=
        (hr _ (Nat.mul_pos hn hd)).2 _ (fun i j h => hf _ _ (Nat.div_le_div_right h))
    constructor
    · intro h n d hn hd
      exact (hdil n d hn hd id ordered_id).symm.trans (h n d hn hd id ordered_id)
    · intro h n d hn hd f hf
      rw [hdil n d hn hd f hf,h n d hn hd]
      exact ((hr n hn).2 f hf).symm

def sample (M m : Nat) : Select := fun n f => f (m*n/M)

theorem sample_valid {M m : Nat} (hm : m < M) :
    (Sound (sample M m) ∧ Commutes (sample M m)) ∧ ScaleInvariant (sample M m) := by
    have hv : Sound (sample M m) ∧ Commutes (sample M m) := by
        apply rank_rule (k := fun n => m*n/M)
        intro n hn
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr
        rw [Nat.mul_comm n M]
        exact Nat.mul_lt_mul_of_pos_right hm hn
    refine ⟨hv,(scaling_criterion hv).mpr ?_⟩
    intro n d _ hd
    change m*(n*d)/M/d = m*n/M
    rw [Nat.div_div_eq_div_mul,← Nat.mul_assoc,Nat.mul_div_mul_right _ _ hd]

def Hits (M n a b k : Nat) : Nat :=
    match k with
    | 0 => 0
    | j+1 => Hits M n a b j + if a ≤ sample M j n id ∧ sample M j n id < b then 1 else 0

def ceiling (M n c : Nat) : Nat := (c*M+n-1)/n

theorem prefix_cut {M n : Nat} (hM : 0 < M) (hn : 0 < n) (j c : Nat) :
    sample M j n id < c ↔ j < ceiling M n c := by
    change j*n/M < c ↔ j+1 ≤ (c*M+n-1)/n
    rw [Nat.div_lt_iff_lt_mul hM,Nat.le_div_iff_mul_le hn,Nat.succ_mul]
    constructor <;> intro hh <;> omega

theorem prefix_scan {M n : Nat} (hM : 0 < M) (hn : 0 < n) (k c : Nat) :
    Hits M n 0 c k = min k (ceiling M n c) := by
    induction k with
    | zero => rw [Hits,Nat.zero_min]
    | succ k ih =>
        rw [Hits,ih]
        by_cases h : k < ceiling M n c
        · rw [ite_eq_left ⟨Nat.zero_le _,(prefix_cut hM hn k c).mpr h⟩]
          omega
        · rw [ite_eq_right (fun e => h ((prefix_cut hM hn k c).mp e.2))]
          omega

theorem prefix_frequency {M n c : Nat} (hM : 0 < M) (hn : 0 < n) (hc : c ≤ n) :
    Hits M n 0 c M = ceiling M n c := by
    have ht : ceiling M n c ≤ M := by
        by_cases h : M < ceiling M n c
        · have hh := (prefix_cut hM hn M c).mpr h
          change M*n/M < c at hh
          rw [Nat.mul_div_cancel_left _ hM] at hh
          omega
        · omega
    rw [prefix_scan hM hn,Nat.min_eq_right ht]

theorem prefix_error {M n c : Nat} (hM : 0 < M) (hn : 0 < n) (hc : c ≤ n) :
    c*M ≤ Hits M n 0 c M * n ∧ Hits M n 0 c M * n < c*M+n := by
    rw [prefix_frequency hM hn hc,ceiling]
    have hu := Nat.div_mul_le_self (c*M+n-1) n
    have hl := Nat.lt_mul_div_succ (c*M+n-1) hn
    rw [Nat.mul_succ,Nat.mul_comm n] at hl
    constructor <;> omega

theorem interval_split {a b : Nat} (hab : a ≤ b) (M n k : Nat) :
    Hits M n 0 a k + Hits M n a b k = Hits M n 0 b k := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Hits,Hits,Hits]
        by_cases ha : sample M k n id < a
        · rw [ite_eq_left ⟨Nat.zero_le _,ha⟩,
              ite_eq_right (fun v => (Nat.not_le.mpr ha) v.1),
              ite_eq_left ⟨Nat.zero_le _,Nat.lt_of_lt_of_le ha hab⟩]
          omega
        · rw [ite_eq_right (fun e => ha e.2)]
          by_cases hb : sample M k n id < b
          · rw [ite_eq_left ⟨Nat.le_of_not_gt ha,hb⟩,ite_eq_left ⟨Nat.zero_le _,hb⟩]
            omega
          · rw [ite_eq_right (fun e => hb e.2),ite_eq_right (fun e => hb e.2)]
            exact ih

theorem interval_discrepancy {a b M n : Nat} (hab : a ≤ b) (hb : b ≤ n) (hM : 0 < M)
    (hn : 0 < n) :
    (b-a)*M < Hits M n a b M * n + n ∧ Hits M n a b M * n < (b-a)*M + n := by
    have ha' := prefix_error hM hn (Nat.le_trans hab hb)
    have hb' := prefix_error hM hn hb
    rw [← interval_split hab,Nat.add_mul] at hb'
    rw [Nat.sub_mul]
    constructor <;> omega

def binary (c : Nat) : Bins := fun i => if i < c then 0 else 1

theorem binary_ordered (c : Nat) : Ordered (binary c) := by
    intro i j h
    unfold binary
    split <;> split <;> omega

theorem cumulative {w : Select} (hw : Sound w ∧ Commutes w)
    {n : Nat} (hn : 0 < n) (c : Nat) :
    w n (binary c) = 0 ↔ w n id < c := by
    have h : w n (binary c) = binary c (w n id) :=
        hw.2 n hn id ordered_id _ (binary_ordered c)
    rw [h,binary]
    split <;> constructor <;> intro hh <;> omega

def SameSupport (n m : Nat) (f g : Bins) : Prop :=
    (∀ i, i < n → ∃ j, j < m ∧ f i = g j) ∧ (∀ j, j < m → ∃ i, i < n ∧ g j = f i)

def SupportOnly (w : Select) : Prop :=
    ∀ n m, 0 < n → 0 < m → ∀ f g, Ordered f → Ordered g →
    SameSupport n m f g → w n f = w m g

theorem two_support {n c : Nat} (hc : 0 < c) (hcn : c < n) :
    SameSupport n 2 (binary c) id := by
    constructor
    · intro i _
      refine ⟨binary c i,?_,rfl⟩
      unfold binary
      split <;> decide
    · intro j hj
      change ∃ i, i < n ∧ j = binary c i
      by_cases h : j = 0
      · exact ⟨0,by omega,by rw [h,binary,ite_eq_left hc]⟩
      · exact ⟨c,hcn,by rw [binary,ite_eq_right (Nat.lt_irrefl _)]; omega⟩

theorem support_classification {w : Select} (hw : Sound w ∧ Commutes w) :
    SupportOnly w ↔ First w ∨ Last w := by
    have hr := (rank_classification w).mp hw
    constructor
    · intro h
      have hh (n c : Nat) (hn : 0 < n) (hc : 0 < c) (hcn : c < n) :
          w 2 id = 0 ↔ w n id < c := by
          rw [← h n 2 hn (by decide) _ _ (binary_ordered c) ordered_id (two_support hc hcn)]
          exact cumulative hw hn c
      by_cases hs : w 2 id = 0
      · left
        intro n hn f hf
        have hk : w n id < n := (hr n hn).1
        have he : w n id = 0 := by
            by_cases h1 : 1 < n
            · have := (hh n 1 hn (by decide) h1).mp hs
              omega
            · omega
        exact ((hr n hn).2 f hf).trans (congrArg f he)
      · right
        intro n hn f hf
        have hk : w n id < n := (hr n hn).1
        have he : w n id = n - 1 := by
            by_cases h1 : 1 < n
            · have hh0 : ¬w n id < n-1 := fun hlt => hs ((hh n (n-1) hn (by omega) (by omega)).mpr hlt)
              omega
            · omega
        exact ((hr n hn).2 f hf).trans (congrArg f he)
    · intro h n m hn hm f g hf hg hs
      rcases h with h | h
      · rw [h n hn f hf,h m hm g hg]
        obtain ⟨j,_,hj⟩ := hs.1 0 hn
        obtain ⟨i,_,hi⟩ := hs.2 0 hm
        have := hf 0 i (Nat.zero_le _)
        have := hg 0 j (Nat.zero_le _)
        omega
      · rw [h n hn f hf,h m hm g hg]
        obtain ⟨j,hjm,hj⟩ := hs.1 (n-1) (by omega)
        obtain ⟨i,hin,hi⟩ := hs.2 (m-1) (by omega)
        have := hf i (n-1) (by omega)
        have := hg j (m-1) (by omega)
        omega

theorem interior_no_restart : ¬Restart (sample 2 1) := by
    intro h
    rcases (restart_classification (sample_valid (by decide : 1 < 2)).1).mp h with h | h
    · exact (by decide : sample 2 1 3 id ≠ id 0) (h 3 (by decide) id ordered_id)
    · exact (by decide : sample 2 1 3 id ≠ id (3-1)) (h 3 (by decide) id ordered_id)

def repeats (w : Select) (k : Nat) : Nat :=
    match k with
    | 0 => 0
    | j+1 => repeats w j + if w 2 id = 0 then 1 else 0

theorem balanced_deterministic (w : Select) (k : Nat) :
    repeats w k = 0 ∨ repeats w k = k := by
    by_cases h : w 2 id = 0
    · right
      induction k with
      | zero => rfl
      | succ k ih => rw [repeats,ih,ite_eq_left h]
    · left
      induction k with
      | zero => rfl
      | succ k ih => rw [repeats,ih,ite_eq_right h]

theorem balanced_discrepancy (w : Select) (k : Nat) :
    (repeats w (k+k) - k) + (k - repeats w (k+k)) = k := by
    rcases balanced_deterministic w (k+k) with h | h <;> rw [h] <;> omega

end LocalStar.Rootless.OrderedMemory
