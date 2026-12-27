import Phase3_0270.Threshold

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


def divDown (d : TreeN) : TreeN → TreeN
  | [] => o
  | _::n => if L (s (divDown d n)*s d) (s n) then s (divDown d n) else divDown d n

theorem div_bounds (d n : TreeN) :
    L (divDown d n*s d) n ∧ TreeN.PathLT n (s (divDown d n)*s d) := by
  induction n with
  | nil =>
    change L (o*s d) o ∧ TreeN.PathLT o (u*s d)
    rw [TreeN.zero_mul,TreeN.one_mul]
    exact ⟨TreeN.zero_le _,TreeN.lt_succ_of_le (TreeN.zero_le _)⟩
  | cons h n ih =>
    cases h
    change L (divDown d (s n)*s d) (s n) ∧ TreeN.PathLT (s n) (s (divDown d (s n))*s d)
    rw [show divDown d (s n) = if L (s (divDown d n)*s d) (s n) then s (divDown d n)
      else divDown d n from rfl]
    split
    · next ht =>
      refine ⟨ht,?_⟩
      rw [TreeN.succ_mul,TreeN.add_comm,TreeN.add_succ]
      exact TreeN.lt_succ_of_le (TreeN.le_trans (TreeN.succ_le_of_lt ih.2) (TreeN.le_add _ _))
    · next ht =>
      exact ⟨TreeN.le_trans ih.1 (TreeN.le_succ n),TreeN.lt_of_succ_le
        (TreeN.le_of_not_lt (fun h => ht (TreeN.le_of_lt_succ h)))⟩

def thinned (i : Bool) (d k : TreeN) := divDown d (pick i k)

theorem priced_unit (i : Bool) : Priced i 𝟙 (pick i) := by
  intro k
  apply of_spec (r := eval (carry i k))
  rw [LocalGate.Spec,ideal_history,mul_one]
  exact CNNA.IntrinsicCounter.calibrated i k

theorem priced_thinned (i : Bool) (d : TreeN) :
    Priced i (num (s d)) (thinned i d) := by
  intro k
  obtain ⟨hl,hu⟩ := div_bounds d (pick i k)
  obtain ⟨h,g⟩ := priced_unit i k
  rw [mul_one] at h g
  unfold Cell thinned
  rw [← TreeR.natR_mul,← TreeR.natR_mul]
  exact ⟨TreeR.le_trans (ofQ_le_ofQ (TOField.natCast_le hl)) h,
    TreeR.lt_of_lt_of_le g (ofQ_le_ofQ (TOField.natCast_le (TreeN.succ_le_of_lt hu)))⟩

theorem stable_thinned (i : Bool) (d k : TreeN) (h : pick i (s k) = pick i k) :
    thinned i d (s k) = thinned i d k := congrArg (divDown d) h


private theorem counted (k : TreeN) : pick false (s k)+pick true (s k) = k := by
  rw [pick_run,pick_run]
  exact total_after_zero apparatus.out k

theorem one_stable (k : TreeN) :
    pick false (s k) = pick false k ∨ pick true (s k) = pick true k := by
  rcases pick_update false k with ha|ha
  · exact Or.inl ha.2.1
  rcases pick_update true k with hb|hb
  · exact Or.inr hb.2.1
  have hh := counted k
  rw [ha.2.1,hb.2.1,TreeN.add_succ,TreeN.succ_add] at hh
  cases k with
  | nil => nomatch hh
  | cons h n =>
    cases h
    change s (s (pick false (s n)+pick true (s n))) = s n at hh
    rw [counted] at hh
    have hu := TreeN.lt_succ_self (s n)
    rw [hh] at hu
    exact False.elim (TreeN.not_lt_of_le (TreeN.le_refl _) hu)

theorem no_double (d e k : TreeN) :
    thinned false d (s k) = thinned false d k ∨ thinned true e (s k) = thinned true e k := by
  rcases one_stable k with h|h
  · exact Or.inl (stable_thinned false d k h)
  · exact Or.inr (stable_thinned true e k h)

theorem two_three :
    Priced false (num TreeN.two) (thinned false u) ∧
    Priced true (num (s TreeN.two)) (thinned true TreeN.two) ∧
    ∀ k, thinned false u (s k) = thinned false u k ∨
      thinned true TreeN.two (s k) = thinned true TreeN.two k :=
  ⟨priced_thinned false u,priced_thinned true TreeN.two,no_double u TreeN.two⟩

private theorem div_succ (d n : TreeN) :
    divDown d (s n) =
      if L (s (divDown d n)*s d) (s n) then s (divDown d n) else divDown d n := rfl

private theorem pause (d n : TreeN)
    (h : divDown (s d) (s n) ≠ divDown (s d) n) :
    divDown (s d) (s (s n)) = divDown (s d) (s n) := by
  have he : divDown (s d) (s n) = s (divDown (s d) n) := by
    rw [div_succ] at h ⊢
    split
    · rfl
    · next no =>
      rw [ite_eq_right no] at h
      exact False.elim (h rfl)
  have hl := TreeN.succ_le_of_lt (div_bounds (s d) n).2
  have hu : TreeN.PathLT (s (s n)) (s (divDown (s d) (s n))*s (s d)) := by
    rw [he,TreeN.succ_mul,TreeN.add_comm,TreeN.add_succ,TreeN.add_succ]
    apply TreeN.lt_succ_of_le
    exact TreeN.succ_le_of_lt (TreeN.lt_succ_of_le (TreeN.le_trans hl (TreeN.le_add _ _)))
  rw [div_succ (s d) (s n),ite_eq_right (fun l => TreeN.not_lt_of_le l hu)]

private theorem next_stable (i : Bool) (d k j : TreeN)
    (h : thinned i (s d) (s k) ≠ thinned i (s d) k)
    (he : pick i j = pick i (s k)) :
    thinned i (s d) (s j) = thinned i (s d) j := by
  rcases pick_update i k with hk|hk
  · exact False.elim (h (stable_thinned _ _ _ hk.2.1))
  rcases pick_update i j with hj|hj
  · exact stable_thinned _ _ _ hj.2.1
  unfold thinned at h ⊢
  rw [hj.2.1,he,hk.2.1]
  rw [hk.2.1] at h
  exact pause _ _ h

def Still (d e k : TreeN) : Prop :=
  thinned false d (s k) = thinned false d k ∧ thinned true e (s k) = thinned true e k

theorem gap_in_three (d e k : TreeN) :
    Still (s d) (s e) k ∨ Still (s d) (s e) (s k) ∨ Still (s d) (s e) (s (s k)) := by
  rcases no_double (s d) (s e) k with ha|hb
  · by_cases hb : thinned true (s e) (s k) = thinned true (s e) k
    · exact Or.inl ⟨ha,hb⟩
    have hu := next_stable _ _ _ (s k) hb rfl
    by_cases h : thinned false (s d) (s (s k)) = thinned false (s d) (s k)
    · exact Or.inr (Or.inl ⟨h,hu⟩)
    rcases one_stable (s k) with hn|hn
    · exact False.elim (h (stable_thinned _ _ _ hn))
    exact Or.inr (Or.inr ⟨next_stable _ _ _ _ h rfl,next_stable _ _ _ _ hb hn⟩)
  · by_cases ha : thinned false (s d) (s k) = thinned false (s d) k
    · exact Or.inl ⟨ha,hb⟩
    have hu := next_stable _ _ _ (s k) ha rfl
    by_cases h : thinned true (s e) (s (s k)) = thinned true (s e) (s k)
    · exact Or.inr (Or.inl ⟨hu,h⟩)
    rcases one_stable (s k) with hn|hn
    · exact Or.inr (Or.inr ⟨next_stable _ _ _ _ ha hn,next_stable _ _ _ _ h rfl⟩)
    exact False.elim (h (stable_thinned _ _ _ hn))

end CNNA.PaperECalibration
