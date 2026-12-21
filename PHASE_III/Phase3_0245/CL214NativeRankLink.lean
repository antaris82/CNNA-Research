import Phase3_0245.CL214NativeRanks
import Phase3_0245.CL214NativeFrequency

namespace LocalStar.Rootless.NativeRankLink
open NativeRanks NativeFrequency

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local infix:50 " ≺ " => TreeN.PathLT
local infix:50 " ≼ " => TreeN.PathLE

def sample (M j : TreeN) : Select := fun n f => f (rank M j n)

theorem sample_valid {M j : TreeN} (hj : j ≺ M) :
    Sound (sample M j) ∧ Commutes (sample M j) :=
    rank_rule (k := rank M j) (fun _ hn => rank_lt hj hn)

theorem merged {M j n : TreeN} (hj : j ≺ M) (hn : o ≺ n)
    {f g : Bins} (hf : Ordered f) (hg : Ordered g) :
    sample M j n (g ∘ f) = g (sample M j n f) :=
    (sample_valid hj).2 n hn f hf g hg

theorem sample_cut {M j n : TreeN} (hj : j ≺ M) (hn : o ≺ n) (c : TreeN) :
    sample M j n (binary c) = o ↔ j*n ≺ M*c :=
    (cumulative (sample_valid hj) hn c).trans (rank_cut hj hn c)

theorem sample_count {M j n c : TreeN} (hj : j ≺ M) (hn : o ≺ n) (hc : c ≼ n) :
    sample M j n (binary c) = o ↔ j ≺ count M n c :=
    (sample_cut hj hn c).trans (prefix_cut hn hc j)

theorem sample_interval {M j n : TreeN} (hj : j ≺ M) (hn : o ≺ n) (a b : TreeN) :
    (sample M j n (binary a) ≠ o ∧ sample M j n (binary b) = o) ↔
        M*a ≼ j*n ∧ j*n ≺ M*b := by
  constructor
  · intro h
    exact ⟨TreeN.le_of_not_lt (fun k => h.1 ((sample_cut hj hn a).mpr k)),
      (sample_cut hj hn b).mp h.2⟩
  · intro h
    exact ⟨fun k => TreeN.not_lt_of_le h.1 ((sample_cut hj hn a).mp k),
      (sample_cut hj hn b).mpr h.2⟩

theorem tally_step {M j n : TreeN} (hj : j ≺ M) (hn : o ≺ n) (a b : TreeN) :
    Hits M n a b (s j) = if sample M j n (binary a) ≠ o ∧ sample M j n (binary b) = o
        then s (Hits M n a b j) else Hits M n a b j := by
    rw [hits_succ]
    by_cases h : M*a ≼ j*n ∧ j*n ≺ M*b
    · rw [ite_eq_left h,ite_eq_left ((sample_interval hj hn a b).mpr h)]
    · rw [ite_eq_right h,ite_eq_right (fun k => h ((sample_interval hj hn a b).mp k))]

def Repeats (d n : TreeN) (f g : Bins) : Prop :=
    ∀ i, i ≺ n → ∀ r, i*d ≼ r → r ≺ s i*d → g r = f i

def Invariant (w : Select) : Prop :=
    ∀ n d, o ≺ n → o ≺ d → ∀ f g, Ordered f → Ordered g →
      Repeats d n f g → w (n*d) g = w n f

theorem sample_invariant {M j : TreeN} (hj : j ≺ M) : Invariant (sample M j) := by
    intro n d hn hd f g _ _ hr
    obtain ⟨hl,hu⟩ := rank_scale hj hn hd
    exact hr _ (rank_lt hj hn) _ hl hu

theorem binary_repeats (c d n : TreeN) : Repeats d n (binary c) (binary (c*d)) := by
    intro i _ r hl hu
    unfold binary
    by_cases hi : i ≺ c
    · have h := TreeN.mul_le_mul_left d (TreeN.succ_le_of_lt hi)
      rw [TreeN.mul_comm d (s i),TreeN.mul_comm d c] at h
      rw [ite_eq_left (TreeN.lt_of_lt_of_le hu h),ite_eq_left hi]
    · have h := TreeN.mul_le_mul_left d (TreeN.le_of_not_lt hi)
      rw [TreeN.mul_comm d c,TreeN.mul_comm d i] at h
      rw [ite_eq_right (TreeN.not_lt_of_le (TreeN.le_trans h hl)),ite_eq_right hi]

theorem scale_binary {M j n d : TreeN} (hj : j ≺ M) (hn : o ≺ n) (hd : o ≺ d) (c : TreeN) :
    sample M j (n*d) (binary (c*d)) = sample M j n (binary c) := by
    exact sample_invariant hj n d hn hd _ _ (binary_ordered c) (binary_ordered _) (binary_repeats c d n)

theorem scaling_criterion {w : Select} (hw : Sound w ∧ Commutes w) :
    Invariant w ↔ ∀ n d, o ≺ n → o ≺ d →
        w n id*d ≼ w (n*d) id ∧ w (n*d) id ≺ s (w n id)*d := by
    constructor
    · intro hi n d hn hd
      have cut (c : TreeN) : w (n*d) id ≺ c*d ↔ w n id ≺ c := by
          have he := hi n d hn hd _ _ (binary_ordered c) (binary_ordered _) (binary_repeats c d n)
          exact (cumulative hw (TreeN.mul_pos hn hd) _).symm.trans
              (Iff.trans (iff_of_eq (congrArg (fun r => r = o) he)) (cumulative hw hn c))
      exact ⟨TreeN.le_of_not_lt (fun h => TreeN.lt_irrefl _ ((cut _).mp h)),
          (cut _).mpr (TreeN.lt_succ_self _)⟩
    · intro h n d hn hd f g hf hg hr
      have a := (rank_classification w).mp hw
      rw [(a _ (TreeN.mul_pos hn hd)).2 g hg,(a _ hn).2 f hf]
      exact hr _ (a _ hn).1 _ (h _ _ hn hd).1 (h _ _ hn hd).2

def repeats (w : Select) : TreeN → TreeN
    | [] => o
    | _ :: k => if w two id = o then s (repeats w k) else repeats w k

theorem balanced_deterministic (w : Select) (k : TreeN) :
    repeats w k = o ∨ repeats w k = k := by
    by_cases h : w two id = o
    · right
      induction k with
      | nil => rfl
      | cons c k ih =>
          cases c
          rw [repeats,ite_eq_left h,ih]
          rfl
    · left
      induction k with
      | nil => rfl
      | cons c k ih => rw [repeats,ite_eq_right h,ih]

theorem absorbed {a b : TreeN} (h : a ≼ b) : TreeN.diff b a = o := by
    induction h with
    | zero_le k => cases k <;> rfl
    | succ_le _ _ _ ih => exact ih

theorem balanced_discrepancy (w : Select) (k : TreeN) :
    TreeN.diff k (repeats w (k+k)) + TreeN.diff (repeats w (k+k)) k = k := by
    rcases balanced_deterministic w (k+k) with e | e
    · rw [e,absorbed (TreeN.zero_le k),TreeN.zero_add]
      rfl
    · have h := TreeN.add_le_add_left k (TreeN.zero_le k)
      rw [TreeN.add_zero] at h
      rw [e,TreeN.diff_add,absorbed h,TreeN.add_zero]

theorem balanced_walk (k : TreeN) : count (k+k) two u = k := by
    have e := interval_multiple (TreeN.zero_le u) (TreeN.le_of_lt (TreeN.lt_succ_self u)) (TreeN.zero_lt_succ u) k
    change Hits (k*s u) two o u (k*s u) = k*u at e
    rw [TreeN.mul_succ,TreeN.mul_one] at e
    exact e

theorem frozen_vs_walk (w : Select) (k : TreeN) :
    TreeN.diff (count (k+k) two u) (repeats w (k+k)) +
    TreeN.diff (repeats w (k+k)) (count (k+k) two u) = k := by
    rw [balanced_walk,balanced_discrepancy]

theorem rank_middle : sample two u (s two) id = u := rfl

theorem interior_not_first : ¬ First (sample two u) := by
    intro h
    have he := h (s two) (TreeN.zero_lt_succ _) id ordered_id
    rw [rank_middle] at he
    exact TreeN.succ_ne_zero _ he

theorem interior_not_last : ¬ Last (sample two u) := by
    intro h
    have he := h (s two) (TreeN.zero_lt_succ _) id ordered_id
    rw [rank_middle] at he
    exact TreeN.ne_of_lt (TreeN.lt_succ_self u) he

theorem interior_no_restart : ¬ Restart (sample two u) := by
    intro h
    have hw := sample_valid (TreeN.lt_succ_self u)
    exact ((restart_classification hw).mp h).elim interior_not_first interior_not_last

theorem interior_no_prefix : ¬ PrefixStable (sample two u) := by
    intro h
    have hw := sample_valid (TreeN.lt_succ_self u)
    exact interior_not_first ((irrevocable_iff_first _ hw.1).mp h)

theorem interior_not_support_only : ¬ SupportOnly (sample two u) := by
    intro h
    have hw := sample_valid (TreeN.lt_succ_self u)
    exact ((support_classification hw).mp h).elim interior_not_first interior_not_last

end LocalStar.Rootless.NativeRankLink
