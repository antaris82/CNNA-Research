import TreeNumbers.PathOrder

namespace LocalStar.Rootless.NativeFrequency

open TreeN

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local infix:50 " ≺ " => TreeN.PathLT
local infix:50 " ≼ " => TreeN.PathLE

def Hits (M n a b : TreeN) : TreeN → TreeN
    | [] => o
    | _ :: j =>
        if M*a ≼ j*n ∧ j*n ≺ M*b then s (Hits M n a b j) else Hits M n a b j

def count (M n c : TreeN) := Hits M n o c M

theorem hits_succ (M n a b j : TreeN) :
    Hits M n a b (s j) =
        if M*a ≼ j*n ∧ j*n ≺ M*b then s (Hits M n a b j) else Hits M n a b j := rfl

theorem prefix_succ (M n c j : TreeN) :
    Hits M n o c (s j) =
        if j*n ≺ M*c then s (Hits M n o c j) else Hits M n o c j := by
    rw [hits_succ,TreeN.mul_zero]
    by_cases h : j*n ≺ M*c
    · rw [ite_eq_left ⟨zero_le _,h⟩,ite_eq_left h]
    · rw [ite_eq_right (fun k => h k.2),ite_eq_right h]

theorem hits_bound (M n a b k : TreeN) : Hits M n a b k ≼ k := by
    induction k with
    | nil => exact le_refl _
    | cons c k ih =>
        cases c
        change Hits M n a b (s k) ≼ s k
        rw [hits_succ]
        split
        · exact PathLE.succ_le _ _ ih
        · exact le_trans ih (le_of_lt (lt_succ_self k))

theorem prefix_scan (M n c k : TreeN) (hn : o ≺ n) :
    (Hits M n o c k = k ∨ M*c ≼ Hits M n o c k * n) ∧
        Hits M n o c k * n ≺ M*c + n := by
    induction k with
    | nil =>
        refine ⟨Or.inl rfl,?_⟩
        change o ≺ M*c + n
        rw [TreeN.add_comm]
        exact add_pos_left _ hn
    | cons d k ih =>
        cases d
        change (Hits M n o c (s k) = s k ∨ M*c ≼ Hits M n o c (s k) * n) ∧
            Hits M n o c (s k) * n ≺ M*c + n
        rw [prefix_succ]
        by_cases h : k*n ≺ M*c
        · rw [ite_eq_left h]
          have he : Hits M n o c k = k := by
            rcases ih.1 with h'|h'
            · exact h'
            · have hu := mul_le_mul_left n (hits_bound M n o c k)
              rw [TreeN.mul_comm n,TreeN.mul_comm n] at hu
              exact (not_lt_of_le (le_trans h' hu) h).elim
          rw [he,succ_mul,TreeN.add_comm n]
          exact ⟨Or.inl rfl,add_lt_add_right _ h⟩
        · rw [ite_eq_right h]
          refine ⟨Or.inr ?_,ih.2⟩
          rcases ih.1 with h'|h'
          · rw [h']
            exact le_of_not_lt h
          · exact h'

theorem prefix_error {M n c : TreeN} (hn : o ≺ n) (hc : c ≼ n) :
    M*c ≼ count M n c * n ∧ count M n c * n ≺ M*c+n := by
    obtain ⟨h,hh⟩ := prefix_scan M n c M hn
    refine ⟨?_,hh⟩
    unfold count
    rcases h with e|e
    · rw [e]
      exact mul_le_mul_left M hc
    · exact e

theorem prefix_cut {M n c : TreeN} (hn : o ≺ n) (hc : c ≼ n) (j : TreeN) :
    j*n ≺ M*c ↔ j ≺ count M n c := by
    obtain ⟨lo,hi⟩ := prefix_error (M := M) hn hc
    constructor
    · intro h
      have hh := lt_of_lt_of_le h lo
      rw [TreeN.mul_comm j, TreeN.mul_comm (count M n c)] at hh
      exact lt_of_mul_lt_mul_left hh
    · intro h
      have hh := mul_le_mul_left n (succ_le_of_lt h)
      rw [TreeN.mul_comm n (s j),TreeN.mul_comm n (count M n c),succ_mul] at hh
      rw [TreeN.add_comm (M*c)] at hi
      exact lt_of_add_lt_add_left (lt_of_le_of_lt hh hi)

theorem prefix_frequency {M n c : TreeN} (hn : o ≺ n) (hc : c ≼ n) (q : TreeN) :
    count M n c = q ↔ M*c ≼ q*n ∧ ∀ j, j ≺ q → j*n ≺ M*c := by
    constructor
    · rintro rfl
      exact ⟨(prefix_error hn hc).1,fun j h => (prefix_cut hn hc j).mpr h⟩
    · rintro ⟨hl,hu⟩
      exact le_antisymm (le_of_not_lt (fun h => not_lt_of_le hl ((prefix_cut hn hc q).mpr h)))
          (le_of_not_lt (fun h => not_lt_of_le (prefix_error hn hc).1 (hu _ h)))

theorem interval_split {a b : TreeN} (hab : a ≼ b) (M n k : TreeN) :
    Hits M n o a k + Hits M n a b k = Hits M n o b k := by
    induction k with
    | nil => rfl
    | cons c k ih =>
        cases c
        change Hits M n o a (s k) + Hits M n a b (s k) = Hits M n o b (s k)
        rw [prefix_succ,prefix_succ,hits_succ]
        by_cases ha : k*n ≺ M*a
        · have hb := lt_of_lt_of_le ha (mul_le_mul_left M hab)
          rw [ite_eq_left ha,ite_eq_left hb,ite_eq_right (fun h => not_lt_of_le h.1 ha),
              succ_add,ih]
        · rw [ite_eq_right ha]
          by_cases hb : k*n ≺ M*b
          · rw [ite_eq_left ⟨le_of_not_lt ha,hb⟩,ite_eq_left hb,add_succ,ih]
          · rw [ite_eq_right (fun h => hb h.2),ite_eq_right hb]
            exact ih

theorem interval_discrepancy {a b M n : TreeN} (hab : a ≼ b) (hb : b ≼ n) (hn : o ≺ n) :
    M * diff a b ≺ Hits M n a b M * n + n ∧ Hits M n a b M * n ≺ M * diff a b + n := by
    obtain ⟨al,au⟩ := prefix_error (M := M) hn (le_trans hab hb)
    obtain ⟨bl,bu⟩ := prefix_error (M := M) hn hb
    have e : M*b = M*a + M*diff a b := by rw [← left_distrib,add_diff hab]
    unfold count at al au bl bu
    rw [← interval_split hab,TreeN.right_distrib,e] at bl bu
    constructor
    · have h := lt_of_le_of_lt bl (add_lt_add_right (Hits M n a b M*n) au)
      rw [TreeN.add_assoc,TreeN.add_comm n] at h
      exact lt_of_add_lt_add_left h
    · have h := lt_of_le_of_lt (add_le_add_right (Hits M n a b M*n) al) bu
      rw [TreeN.add_assoc] at h
      exact lt_of_add_lt_add_left h

theorem interval_join {a b c : TreeN} (hab : a ≼ b) (hbc : b ≼ c) (M n k : TreeN) :
    Hits M n a b k + Hits M n b c k = Hits M n a c k := by
    apply TreeN.add_left_cancel (k := Hits M n o a k)
    rw [← TreeN.add_assoc,interval_split hab,interval_split hbc,interval_split (le_trans hab hbc)]

def scan (M x : TreeN) : TreeN → TreeN
    | [] => o
    | _ :: k => if x ≺ M*s k then scan M x k else s k

theorem scan_bounds {M x c : TreeN} (hc : x ≺ M*c) :
    scan M x c ≺ c ∧ M*scan M x c ≼ x ∧ x ≺ M*s (scan M x c) := by
    induction c with
    | nil =>
        change x ≺ M*o at hc
        rw [TreeN.mul_zero] at hc
        exact (not_lt_zero x hc).elim
    | cons d c ih =>
        cases d
        have hscan : scan M x (s c) = if x ≺ M*s c then scan M x c else s c := rfl
        change scan M x (s c) ≺ s c ∧ M*scan M x (s c) ≼ x ∧ x ≺ M*s (scan M x (s c))
        change x ≺ M*s c at hc
        rw [hscan,ite_eq_left hc]
        by_cases h : x ≺ M*c
        · exact ⟨lt_trans (ih h).1 (lt_succ_self _),(ih h).2⟩
        · have e : scan M x c = c := by
            cases c with
            | nil => rfl
            | cons d c =>
                cases d
                change (if x ≺ M*s c then scan M x c else s c) = s c
                exact ite_eq_right h
          rw [e]
          exact ⟨lt_succ_self _,le_of_not_lt h,hc⟩

def rank (M j n : TreeN) := scan M (j*n) n

theorem rank_bounds {M j n : TreeN} (hj : j ≺ M) (hn : o ≺ n) :
    rank M j n ≺ n ∧ M*rank M j n ≼ j*n ∧ j*n ≺ M*s (rank M j n) := by
    apply scan_bounds
    rw [TreeN.mul_comm j,TreeN.mul_comm M]
    exact mul_lt_mul_left hn hj

theorem rank_lt {M j n : TreeN} (hj : j ≺ M) (hn : o ≺ n) : rank M j n ≺ n :=
    (rank_bounds hj hn).1

theorem rank_cut {M j n : TreeN} (hj : j ≺ M) (hn : o ≺ n) (c : TreeN) :
    rank M j n ≺ c ↔ j*n ≺ M*c := by
    obtain ⟨_,hl,hu⟩ := rank_bounds hj hn
    exact ⟨fun h => lt_of_lt_of_le hu (mul_le_mul_left M (succ_le_of_lt h)),
        fun h => lt_of_mul_lt_mul_left (lt_of_le_of_lt hl h)⟩

theorem rank_interval {M j n : TreeN} (hj : j ≺ M) (hn : o ≺ n) (a b : TreeN) :
    a ≼ rank M j n ∧ rank M j n ≺ b ↔ M*a ≼ j*n ∧ j*n ≺ M*b := by
    exact and_congr ⟨fun h => le_of_not_lt
        (fun h' => not_lt_of_le h ((rank_cut hj hn a).mpr h')),
        fun h => le_of_not_lt (fun h' => not_lt_of_le h ((rank_cut hj hn a).mp h'))⟩ (rank_cut hj hn b)

theorem rank_scale {M j n d : TreeN} (hj : j ≺ M) (hn : o ≺ n) (hd : o ≺ d) :
    rank M j n * d ≼ rank M j (n*d) ∧ rank M j (n*d) ≺ s (rank M j n) * d := by
    apply (rank_interval hj (mul_pos hn hd) _ _).mpr
    rw [← TreeN.mul_assoc,← TreeN.mul_assoc,← TreeN.mul_assoc,
        TreeN.mul_comm _ d,TreeN.mul_comm (j*n) d,TreeN.mul_comm (M*s _) d]
    exact ⟨mul_le_mul_left d (rank_bounds hj hn).2.1,mul_lt_mul_left hd (rank_bounds hj hn).2.2⟩

theorem rank_hit {M j n : TreeN} (hj : j ≺ M) (hn : o ≺ n) (a b : TreeN) :
    Hits M n a b (s j) = if a ≼ rank M j n ∧ rank M j n ≺ b
        then s (Hits M n a b j) else Hits M n a b j := by
    rw [hits_succ]
    by_cases h : a ≼ rank M j n ∧ rank M j n ≺ b
    · rw [ite_eq_left ((rank_interval hj hn a b).mp h),ite_eq_left h]
    · rw [ite_eq_right (fun k => h ((rank_interval hj hn a b).mpr k)),ite_eq_right h]

theorem rank_monotone {M i j n : TreeN} (hij : i ≼ j) (hj : j ≺ M) (hn : o ≺ n) :
    rank M i n ≼ rank M j n := by
    have e := mul_le_mul_left n hij
    rw [TreeN.mul_comm n i,TreeN.mul_comm n j] at e
    apply le_of_lt_succ
    exact (rank_cut (lt_of_le_of_lt hij hj) hn _).mpr
        (lt_of_le_of_lt e (rank_bounds hj hn).2.2)

theorem interval_exact {a b M n q : TreeN} (hab : a ≼ b) (hb : b ≼ n) (hn : o ≺ n)
    (h : M * diff a b = q * n) : Hits M n a b M = q := by
    obtain ⟨hl,hu⟩ := interval_discrepancy (M := M) hab hb hn
    rw [h,TreeN.add_comm _ n,← TreeN.succ_mul] at hl hu
    rw [TreeN.mul_comm _ n,TreeN.mul_comm (s _) n] at hl hu
    exact le_antisymm (le_of_lt_succ (lt_of_mul_lt_mul_left hu))
        (le_of_lt_succ (lt_of_mul_lt_mul_left hl))

theorem interval_multiple {a b n : TreeN} (hab : a ≼ b) (hb : b ≼ n) (hn : o ≺ n)
    (d : TreeN) : Hits (d*n) n a b (d*n) = d * diff a b := by
    apply interval_exact hab hb hn
    rw [TreeN.mul_assoc,TreeN.mul_comm n,← TreeN.mul_assoc]

theorem interval_scale {d : TreeN} (hd : o ≺ d) (M n a b k : TreeN) :
    Hits M (n*d) (a*d) (b*d) k = Hits M n a b k := by
    induction k with
    | nil => rfl
    | cons c k ih =>
        cases c
        change Hits M (n*d) (a*d) (b*d) (s k) = Hits M n a b (s k)
        rw [hits_succ,hits_succ,ih,← TreeN.mul_assoc,← TreeN.mul_assoc,← TreeN.mul_assoc,
            TreeN.mul_comm (M*a) d,TreeN.mul_comm (k*n) d,TreeN.mul_comm (M*b) d]
        by_cases h : M*a ≼ k*n ∧ k*n ≺ M*b
        · rw [ite_eq_left ⟨mul_le_mul_left d h.1,mul_lt_mul_left hd h.2⟩,ite_eq_left h]
        · rw [ite_eq_right (fun g => h ⟨le_of_not_lt
                (fun h' => not_lt_of_le g.1 (mul_lt_mul_left hd h')),lt_of_mul_lt_mul_left g.2⟩),
              ite_eq_right h]

end LocalStar.Rootless.NativeFrequency
