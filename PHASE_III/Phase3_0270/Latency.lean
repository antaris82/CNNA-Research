import Phase3_0270.IntrinsicCounter
import Phase3_0267.TimeCorrelation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperELimit CNNA.IntrinsicCounter
open LocalStar.Rootless.PortBridge
namespace CNNA.Latency

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "S" => r162SqrtSevenReal
local notation "H" => c109Half
local notation "A" => centered weight
local notation "four" => s (s TreeN.two)

def Emits (i : Bool) (k : TreeN) : Prop := pulse (feed i) k = u

theorem exclusive (i : Bool) (k : TreeN) :
    (Emits i k ∧ pulse (feed (!i)) k = o) ∨ (Emits (!i) k ∧ pulse (feed i) k = o) := by
  cases i
  · rcases pulse_pair apparatus.out k with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2,h.1⟩
  · rcases pulse_pair apparatus.out k with h | h
    · exact Or.inr h
    · exact Or.inl ⟨h.2,h.1⟩

private theorem centered_of {i : Bool} {k : TreeN} (h : Emits i k) :
    A k = if i then -H else H := by
  rw [centered]
  cases i
  · change pulse weight k = u at h
    rw [h,natCast_one,ofQ_one,← c109_half_double,add_assoc,add_neg_cancel,add_zero]
    rfl
  · change pulse counterWeight k = u at h
    rcases pulse_pair apparatus.out k with ha|hb
    · rw [h] at ha
      cases ha.2
    · rw [hb.1]
      change ofQ (𝟘 : QStar) + -H = -H
      rw [ofQ_zero,zero_add]

theorem no_four {i : Bool} {k : TreeN}
    (h0 : Emits i k) (h1 : Emits i (s k)) (h2 : Emits i (s (s k))) (h3 : Emits i (s (s (s k)))) :
    False := by
  have hw := window_discrepancy apparatus.out k four
  have he : block A k four = (A k+A (s k))+(A (s (s k))+A (s (s (s k)))) := by
    change 𝟘+A (k+o)+A (k+s o)+A (k+s (s o))+A (k+s (s (s o))) = _
    simp only [zero_add,TreeN.add_succ,TreeN.add_zero,add_assoc]
  rw [he,centered_of h0,centered_of h1,centered_of h2,centered_of h3] at hw
  cases i
  · have hh : S*((H+H)+(H+H)) < S+S := hw.1
    rw [c109_half_double,left_distrib,mul_one] at hh
    exact TreeR.lt_irrefl _ hh
  · have hh : -(S*((-H+ -H)+(-H+ -H))) < S+S := hw.2
    rw [← neg_add,← neg_add,c109_half_double,mul_neg,neg_neg,left_distrib,mul_one] at hh
    exact TreeR.lt_irrefl _ hh

private theorem next (k : TreeN) : TreeN.PathLE k (s (s k)) :=
  TreeN.le_trans (TreeN.le_succ k) (TreeN.le_succ _)

theorem reach (i : Bool) (k : TreeN) :
    ∃ n, TreeN.PathLE k n ∧ TreeN.PathLE n (s (s (s k))) ∧ Emits i n := by
  rcases exclusive i k with a|a
  · exact ⟨k,TreeN.le_refl _,TreeN.le_trans (next _) (TreeN.le_succ _),a.1⟩
  rcases exclusive i (s k) with b|b
  · exact ⟨s k,TreeN.le_succ _,next _,b.1⟩
  rcases exclusive i (s (s k)) with c|c
  · exact ⟨s (s k),next _,TreeN.le_succ _,c.1⟩
  rcases exclusive i (s (s (s k))) with d|d
  · exact ⟨_,TreeN.le_trans (next _) (TreeN.le_succ _),TreeN.le_refl _,d.1⟩
  exact False.elim (no_four a.1 b.1 c.1 d.1)

theorem turn {i : Bool} {k : TreeN} (h : Emits i k) :
    ∃ n, TreeN.PathLE k n ∧ TreeN.PathLE n (s (s k)) ∧ Emits i n ∧ Emits (!i) (s n) := by
  rcases exclusive i (s k) with b|b
  · rcases exclusive i (s (s k)) with c|c
    · rcases exclusive i (s (s (s k))) with d|d
      · exact False.elim (no_four h b.1 c.1 d.1)
      · exact ⟨_,next _,TreeN.le_refl _,c.1,d.1⟩
    · exact ⟨_,TreeN.le_succ _,TreeN.le_succ _,b.1,c.1⟩
  · exact ⟨_,TreeN.le_refl _,next _,h,b.1⟩

theorem switch_within_six (i : Bool) (k : TreeN) :
    ∃ n, TreeN.PathLE k n ∧ TreeN.PathLE n (s (s (s (s (s k))))) ∧
      Emits i n ∧ Emits (!i) (s n) := by
  obtain ⟨j,hl,hu,h⟩ := reach i k
  obtain ⟨n,ha,hb,hc,hd⟩ := turn h
  have hg := TreeN.add_le_add_right (s (s o)) hu
  rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_zero,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero] at hg
  exact ⟨n,TreeN.le_trans hl ha,TreeN.le_trans hb hg,hc,hd⟩

def lagged (i : Bool) : TreeN → TreeN
  | [] => o
  | _::n => if i then pick i n else pick i (s n)

def stock (i : Bool) : TreeN → F
  | [] => 𝟘
  | _::n => if i then eval (carry i n)+eval (feed i n) else eval (carry i (s n))

theorem solvent (i : Bool) (n : TreeN) :
    TreeR.natR (lagged i n) + stock i n = eval (weightPrefix (feed i) n) ∧
    𝟘 ≤ stock i n ∧ stock i n < 𝟙+𝟙 := by
  have hp := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
  rw [zero_add] at hp
  cases n with
  | nil =>
    change (𝟘:F)+𝟘 = eval (qconst 𝟘) ∧ (𝟘:F) ≤ 𝟘 ∧ (𝟘:F) < 𝟙+𝟙
    rw [eval_const,ofQ_zero,add_zero]
    exact ⟨rfl,TreeR.le_refl _,TreeR.lt_trans TreeR.zero_lt_one hp⟩
  | cons d n =>
    cases d
    cases i
    · have h := calibrated false (s n)
      exact ⟨h.1,h.2.1,TreeR.lt_trans h.2.2 hp⟩
    · have h := calibrated true n
      have hw := feed_bound apparatus.out true n
      have hl := TreeR.add_le_add h.2.1 hw.1
      rw [zero_add] at hl
      have hu := TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right _ h.2.2)
        (TreeR.add_le_add_left 𝟙 hw.2)
      refine ⟨?_,hl,hu⟩
      change TreeR.natR (pick true n)+(eval (carry true n)+eval (feed true n)) =
        eval (qadd (weightPrefix (feed true) n) (feed true n))
      rw [← add_assoc,h.1,eval_add]

theorem pick_binary (i : Bool) (n : TreeN) :
    pick i (s n) = pick i n ∨ pick i (s n) = s (pick i n) := by
  rcases pick_update i n with h|h
  · exact Or.inl h.2.1
  · exact Or.inr h.2.1

theorem delayed_binary (i : Bool) (n : TreeN) :
    lagged i (s n) = lagged i n ∨ lagged i (s n) = s (lagged i n) := by
  cases n with
  | nil =>
    cases i
    · exact pick_binary false o
    · exact Or.inl rfl
  | cons d n =>
    cases d
    cases i
    · exact pick_binary false (s n)
    · exact pick_binary true n

theorem marginal (i : Bool) (n : TreeN) :
    pick i n = lagged i n ∨ pick i n = s (lagged i n) := by
  cases n with
  | nil => exact Or.inl rfl
  | cons d n =>
    cases d
    cases i
    · exact Or.inl rfl
    · exact pick_binary true n

private theorem next_pick (i : Bool) (n : TreeN) :
    pick i (s (s n)) = pick i (s n) + pulse (feed i) n := by
  rw [pick_run,pick_run]
  rfl

theorem next_lagged (n : TreeN) :
    lagged false (s (s (s n))) = lagged false (s (s n)) + pulse weight (s n) ∧
    lagged true (s (s (s n))) = lagged true (s (s n)) + pulse counterWeight n :=
  ⟨next_pick false (s n),next_pick true n⟩

theorem repeated_double (k : TreeN) :
    ∃ n, TreeN.PathLE k n ∧ TreeN.PathLE n (s (s (s (s (s k))))) ∧
      ∀ i, lagged i (s (s (s n))) = s (lagged i (s (s n))) := by
  obtain ⟨n,hl,hu,hb,ha⟩ := switch_within_six true k
  change pulse weight (s n) = u at ha
  change pulse counterWeight n = u at hb
  refine ⟨n,hl,hu,?_⟩
  intro i
  cases i
  · rw [(next_lagged n).1,ha,TreeN.add_one]
  · rw [(next_lagged n).2,hb,TreeN.add_one]

theorem repeated_silence (k : TreeN) :
    ∃ n, TreeN.PathLE k n ∧ TreeN.PathLE n (s (s (s (s (s k))))) ∧
      ∀ i, lagged i (s (s (s n))) = lagged i (s (s n)) := by
  obtain ⟨n,hl,hu,ha,hb⟩ := switch_within_six false k
  change pulse weight n = u at ha
  change pulse counterWeight (s n) = u at hb
  have hw : pulse weight (s n) = o := by
    rcases pulse_pair apparatus.out (s n) with h|h
    · rw [hb] at h
      cases h.2
    · exact h.1
  have hg : pulse counterWeight n = o := by
    rcases pulse_pair apparatus.out n with h|h
    · exact h.2
    · rw [ha] at h
      cases h.1
  refine ⟨n,hl,hu,?_⟩
  intro i
  cases i
  · rw [(next_lagged n).1,hw,TreeN.add_zero]
  · rw [(next_lagged n).2,hg,TreeN.add_zero]

private theorem impossible {x : TreeN} (he : s x = x) : False :=
  by
    have h := TreeN.lt_succ_self x
    rw [he] at h
    exact TreeN.lt_irrefl _ h

theorem deferred_credit (k : TreeN) :
    ∃ n, TreeN.PathLE k n ∧ TreeN.PathLE n (s (s (s k))) ∧
      𝟙 ≤ stock true (s (s n)) ∧ ¬ Greatest (eval (weightPrefix counterWeight (s (s n))))
        (lagged true (s (s n))) := by
  obtain ⟨n,hl,hu,hb⟩ := reach true k
  change pulse (feed true) n = u at hb
  have hg := next_pick true n
  rw [hb,TreeN.add_one] at hg
  refine ⟨n,hl,hu,?_,?_⟩
  · rcases pick_update true (s n) with h|h
    · rw [hg] at h
      exact False.elim (impossible h.2.1)
    · exact h.1
  · intro hm
    have hc := maximal_unique (identified true (s (s n))) hm
    rw [hg] at hc
    exact impossible hc

end CNNA.Latency
