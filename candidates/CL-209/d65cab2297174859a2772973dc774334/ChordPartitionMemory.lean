import ChordCountComposition
import LocalStar.BarycentricInfiniteSupport
import Rootless_Global.G632HaarPositiveRationalSquareRoot

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordPartitionMemory
open RationalChordSampler ChordCountComposition ParallelClockWord
local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def increment (b : TreeN) (t u : Q) : TreeN :=
  TreeN.diff (sampleCount b t) (sampleCount b (t+u))

theorem add_nonnegative {t u : Q} (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u) : 𝟘 ≤ t+u := by
  have h := TOField.add_le_add ht hu
  rw [zero_add] at h
  exact h

theorem increment_exact (b : TreeN) (t u : Q) (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u) :
    sampleCount b t + increment b t u = sampleCount b (t+u) :=
  TreeN.add_diff (sample_mono b t (t+u) ht (TOField.le_add_of_nonneg_right hu))

theorem increment_compose (b : TreeN) (t u v : Q)
    (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u) (hv : 𝟘 ≤ v) :
    increment b t u + increment b (t+u) v = increment b t (u+v) := by
  apply TreeN.add_left_cancel (k := sampleCount b t)
  rw [← TreeN.add_assoc,increment_exact b t u ht hu,
    increment_exact b (t+u) v (add_nonnegative ht hu) hv,
    increment_exact b t (u+v) ht (add_nonnegative hu hv),add_assoc]

theorem increment_zero (b : TreeN) (t : Q) : increment b t 𝟘 = o := by
  unfold increment
  rw [add_zero]
  have h := TreeN.diff_add (sampleCount b t) o
  rw [TreeN.add_zero] at h
  exact h

def duration : List Q → Q
  | [] => 𝟘
  | u::us => u+duration us

def issuedPartition (bs : List Block) (b : TreeN) (t : Q) : List Q → List OmegaHaarAnchorIndex
  | [] => []
  | u::us => issuedCuts bs (increment b t u) ++ issuedPartition bs b (t+u) us

theorem duration_nonnegative (us : List Q) (h : ∀ u ∈ us, 𝟘 ≤ u) :
    𝟘 ≤ duration us := by
  induction us with
  | nil => exact TOField.le_refl _
  | cons u us ih =>
      exact add_nonnegative (h u (List.mem_cons_self ..))
        (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem partition_word (bs : List Block) (b : TreeN) (t : Q) (us : List Q)
    (ht : 𝟘 ≤ t) (h : ∀ u ∈ us, 𝟘 ≤ u) :
    issuedPartition bs b t us = issuedCuts bs (increment b t (duration us)) := by
  induction us generalizing t with
  | nil => rw [duration,increment_zero]; rfl
  | cons u us ih =>
      have hu := h u (List.mem_cons_self ..)
      have hus : ∀ v ∈ us, 𝟘 ≤ v := fun v hv => h v (List.mem_cons_of_mem _ hv)
      rw [issuedPartition,ih (t+u) (add_nonnegative ht hu) hus,duration,
        ← increment_compose b t u (duration us) ht hu (duration_nonnegative us hus),
        TreeN.add_comm,issued_add]

theorem first_read (b : TreeN) : readTick b TreeN.one = chord b := by
  change (𝟙 : F) * chord b = _
  rw [one_mul]

theorem below_first (b : TreeN) (t : Q) (ht : 𝟘 ≤ t) (hb : ofQ t < chord b) :
    sampleCount b t = o := by
  rcases TreeN.le_or_lt (sampleCount b t) o with hl | h
  · exact TreeN.le_antisymm hl (TreeN.zero_le _)
  · have hc := TreeR.le_trans (read_mono b (TreeN.succ_le_of_lt h))
      (sample_until_not_next b t ht).1
    change readTick b TreeN.one ≤ ofQ t at hc
    rw [first_read] at hc
    exact False.elim (TreeR.not_lt_of_le hc hb)

theorem at_or_above_first (b : TreeN) (t : Q) (ht : 𝟘 ≤ t)
    (hb : chord b ≤ ofQ t) : sampleCount b t ≠ o := by
  intro h
  have hn := (sample_until_not_next b t ht).2
  rw [h] at hn
  change ¬ readTick b TreeN.one ≤ ofQ t at hn
  rw [first_read] at hn
  exact hn hb

theorem chord_positive (b : TreeN) : (𝟘 : F) < chord b := by
  obtain ⟨x,hx,hxq⟩ := r172PositiveQ_sqrt (chordSq b) (chordSq_pos b)
  have he : x*x = chord b * chord b := hxq.trans (chord_square b).symm
  have hl := r67C_le_of_sq_le x (chord b) (chord_nonneg b) (by rw [he]; exact TreeR.le_refl _)
  exact TreeR.lt_of_lt_of_le hx hl

theorem partition_word_from_zero (bs : List Block) (b : TreeN) (us : List Q)
    (h : ∀ u ∈ us, 𝟘 ≤ u) :
    issuedPartition bs b 𝟘 us = sampledCuts bs b (duration us) := by
  rw [partition_word bs b 𝟘 us (TOField.le_refl _) h]
  unfold increment sampledCuts
  have hc : sampleCount b 𝟘 = o :=
    below_first b 𝟘 (TOField.le_refl _) (chord_positive b)
  rw [zero_add,hc]
  rfl

theorem separating_suffix (b : TreeN) (t v : Q) (ht : 𝟘 ≤ t)
    (h : t < v) (hv : ofQ v < chord b) :
    ∃ u : Q, 𝟘 < u ∧ increment b t u = o ∧ increment b v u = TreeN.one := by
  have hv0 := TOField.le_trans ht (TOField.le_of_lt h)
  have ht0 : (𝟘 : F) ≤ ofQ t := ofQ_le_ofQ ht
  have ht' := TreeR.lt_trans (ofQ_lt_ofQ h) hv
  have hdiff : chord b + -ofQ v < chord b + -ofQ t := by
    have hh := TreeR.add_lt_add_right (-ofQ t + -ofQ v + chord b) (ofQ_lt_ofQ h)
    have h₀ : ofQ t + (-ofQ t + -ofQ v + chord b) = chord b + -ofQ v := by
      rw [← add_assoc,← add_assoc,add_neg_cancel,zero_add,add_comm]
    have h₁ : ofQ v + (-ofQ t + -ofQ v + chord b) = chord b + -ofQ t := by
      rw [add_comm (-ofQ t) (-ofQ v),← add_assoc,← add_assoc,add_neg_cancel,zero_add,add_comm]
    rwa [h₀,h₁] at hh
  obtain ⟨u, hlu, huu⟩ := TreeR.exists_rat_between hdiff
  have hp := TreeR.add_lt_add_right (-ofQ v) hv
  rw [add_neg_cancel] at hp
  have hu : 𝟘 < u := lt_of_ofQ_lt (TreeR.lt_trans hp hlu)
  have hule := TOField.le_of_lt hu
  have hlt : ofQ (t+u) < chord b := by
    have hh := TreeR.add_lt_add_right (ofQ t) huu
    rw [add_assoc,neg_add_cancel,add_zero,add_comm (ofQ u),← ofQ_add] at hh
    exact hh
  have hgt : chord b < ofQ (v+u) := by
    have hh := TreeR.add_lt_add_right (ofQ v) hlu
    rw [add_assoc,neg_add_cancel,add_zero,add_comm (ofQ u),← ofQ_add] at hh
    exact hh
  have hub : ofQ u < chord b := by
    have hh := TreeR.add_le_add_right (ofQ u) ht0
    rw [zero_add,← ofQ_add] at hh
    exact TreeR.lt_of_le_of_lt hh hlt
  have h₀ := below_first b t ht ht'
  have h₁ := below_first b v hv0 hv
  have h₂ := below_first b u hule hub
  refine ⟨u,hu,?_,?_⟩
  · unfold increment
    rw [h₀,below_first b (t+u) (add_nonnegative ht hule) hlt]
    rfl
  · have hn := at_or_above_first b (v+u) (add_nonnegative hv0 hule) (TreeR.le_of_lt hgt)
    rcases sum_exact_or_one_more b v u hv0 hule with hz | ho
    · rw [h₁,h₂] at hz
      exact False.elim (hn hz)
    · unfold increment
      rw [h₁,h₂] at ho
      rw [h₁,ho]
      rfl

theorem sub_tick_state_injective {S : Type} (b : TreeN) (state : Q → S)
    (emit : S → Q → TreeN)
    (correct : ∀ t u : Q, 𝟘 ≤ t → ofQ t < chord b → 𝟘 < u → emit (state t) u = increment b t u)
    {t v : Q} (ht : 𝟘 ≤ t) (hv : 𝟘 ≤ v)
    (htb : ofQ t < chord b) (hvb : ofQ v < chord b) (hs : state t = state v) : t = v := by
  have apart (a d : Q) (ha : 𝟘 ≤ a) (hab : ofQ a < chord b) (hdb : ofQ d < chord b)
      (had : a < d) (he : state a = state d) : False := by
    obtain ⟨u,hu,h₀,h₁⟩ := separating_suffix b a d ha had hdb
    have hd := TOField.le_trans ha (TOField.le_of_lt had)
    have hh := correct a u ha hab hu
    rw [he,correct d u hd hdb hu,h₁,h₀] at hh
    cases hh
  have hl : t ≤ v := by
    rcases TOField.le_or_lt t v with h | h
    · exact h
    · exact False.elim (apart v t hv hvb htb h hs.symm)
  have hr : v ≤ t := by
    rcases TOField.le_or_lt v t with h | h
    · exact h
    · exact False.elim (apart t v ht htb hvb h hs)
  exact TOField.le_antisymm hl hr

theorem no_finite_sub_tick_register {S : Type} (b : TreeN) (states : List S)
    (state : Q → S) (emit : S → Q → TreeN)
    (covers : ∀ t : Q, 𝟘 ≤ t → ofQ t < chord b → ListOps.InL (state t) states)
    (correct : ∀ t u : Q, 𝟘 ≤ t → ofQ t < chord b → 𝟘 < u → emit (state t) u = increment b t u) : False := by
  obtain ⟨q,hq,hqb⟩ := TreeR.exists_rat_between (chord_positive b)
  have hq' : (𝟘 : Q) < q := lt_of_ofQ_lt hq
  let f (n : TreeN) : Q := eps (epsIndex q + n)
  have hf0 (n : TreeN) : 𝟘 ≤ f n := eps_nonneg _
  have hfb (n : TreeN) : ofQ (f n) < chord b := by
    have he := eps_epsIndex_lt hq'
    have hm : f n ≤ eps (epsIndex q) := eps_le_eps (TreeN.le_add (epsIndex q) n)
    exact TreeR.lt_trans (ofQ_lt_ofQ (TOField.lt_of_le_of_lt hm he)) hqb
  refine LocalStar.SComplex.pigeonhole_treeN states (fun n y => state (f n) = y) ?_ ?_
  · intro n m y h₀ h₁
    have he := sub_tick_state_injective b state emit correct (hf0 n) (hf0 m)
      (hfb n) (hfb m) (h₀.trans h₁.symm)
    have strict {i j : TreeN} (h : TreeN.PathLT i j) : f j < f i :=
      eps_lt_of_lt (TreeN.add_lt_add_left (epsIndex q) h)
    rcases TreeN.lt_or_eq_or_gt n m with h | h | h
    · exact False.elim ((TOField.ne_of_lt (strict h)) he.symm)
    · exact h
    · exact False.elim ((TOField.ne_of_lt (strict h)) he)
  · intro n
    exact ⟨state (f n),covers (f n) (hf0 n) (hfb n),rfl⟩

end LocalStar.Rootless.ChordPartitionMemory
