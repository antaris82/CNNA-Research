import Phase3_0257.CL238SchurConflict

open CSR CRing TField TOField
namespace LocalStar.Rootless.SchurSchedule
open JoinedSchur SchurConflict

variable (L R : Side)
local notation "u" => mean L
local notation "v" => mean R
local notation "n" => size L
local notation "m" => size R
local notation "X" => left L R
local notation "Y" => right L R
local notation "Pair" => QStar × QStar

theorem attained_lower_bound (x y : QStar) :
    sideEnergy L u + sideEnergy R v + gap L R ≤ energy L R x y := by
  rw [← gap_identity L R]
  exact minimal L R X Y (solved L R) x y

theorem equality_at_lower_bound (x y : QStar) :
    energy L R x y = sideEnergy L u + sideEnergy R v + gap L R ↔
      x = X ∧ y = Y := by
  rw [← gap_identity L R]
  constructor
  · intro h
    exact JoinedSchur.unique L R X Y (solved L R) x y (le_of_eq h)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem left_initial_count (h : u ≠ v) :
    drop R v u ≤ drop L u v ↔ n ≤ m := by
  constructor
  · intro hg
    apply le_of_not_lt
    intro hm
    exact not_lt_of_le hg (smaller_first R L (Ne.symm h) hm)
  · intro hn
    cases lt_or_le n m with
    | inl hs => exact le_of_lt (smaller_first L R h hs)
    | inr hm => exact le_of_eq (tie L R (le_antisymm hn hm)).symm

theorem initial_by_count (h : u ≠ v) (b : Bool) :
    greedy L R b (u,v) ↔ (if b then m ≤ n else n ≤ m) := by
  cases b
  · exact left_initial_count L R h
  · exact left_initial_count R L (Ne.symm h)

theorem greedy_schedule_counts (h : u ≠ v) (a : TreeN → Bool) :
    (∀ j, greedy L R (a j) (path L R a j)) ↔
      (if a TreeN.zero then m ≤ n else n ≤ m) ∧
        ∀ j, a (TreeN.succ j) = !(a j) := by
  rw [schedule_iff L R h a,initial_by_count L R h]

def loss (x : Pair) : QStar := energy L R x.fst x.snd

def chosenGain (b : Bool) (x : Pair) : QStar :=
  if b then drop R x.snd x.fst else drop L x.fst x.snd

theorem loss_split (b : Bool) (x : Pair) :
    loss L R x = loss L R (move L R b x) + chosenGain L R b x := by
  cases b
  · exact left_drop L R x.fst x.snd
  · exact right_drop L R x.fst x.snd

theorem strict_iff_positive (b : Bool) (x : Pair) :
    loss L R (move L R b x) < loss L R x ↔ 𝟘 < chosenGain L R b x := by
  rw [loss_split L R b x]
  constructor
  · intro h
    apply lt_of_le_of_ne (by
      cases b
      · exact mul_nonneg (le_of_lt (weight_pos L)) (mul_self_nonneg _)
      · exact mul_nonneg (le_of_lt (weight_pos R)) (mul_self_nonneg _))
    intro he
    rw [← he,add_zero] at h
    exact lt_irrefl _ h
  · exact lt_add_of_pos_right

theorem first_strict (h : u ≠ v) (b : Bool) :
    loss L R (move L R b (u,v)) < loss L R (u,v) := by
  apply (strict_iff_positive L R b (u,v)).mpr
  cases b
  · exact initial_positive L R h
  · exact initial_positive R L (Ne.symm h)

theorem successor_strict (h : u ≠ v) (a : TreeN → Bool) (j : TreeN) (b : Bool) :
    loss L R (move L R b (path L R a (TreeN.succ j))) < loss L R (path L R a (TreeN.succ j)) ↔
      b = !(a j) := by
  have hu := unbalanced L R _ _ (path_away L R h a (TreeN.succ j))
  change ¬ balance L R (move L R (a j) (path L R a j)).fst (move L R (a j) (path L R a j)).snd at hu
  rw [strict_iff_positive]
  change 𝟘 < chosenGain L R b (move L R (a j) (path L R a j)) ↔ _
  cases ha : a j <;> rw [ha] at hu
  · have hf := force_right L R (path L R a j).snd hu
    rw [drop_done] at hf
    cases b
    · change 𝟘 < drop L (update L (path L R a j).snd) (path L R a j).snd ↔ false = true
      rw [drop_done]
      exact ⟨fun hbad => False.elim (lt_irrefl _ hbad), fun hbad => nomatch hbad⟩
    · exact ⟨fun _ => rfl,fun _ => hf⟩
  · have hf := force_left L R (path L R a j).fst hu
    rw [drop_done] at hf
    cases b
    · exact ⟨fun _ => rfl,fun _ => hf⟩
    · change 𝟘 < drop R (update R (path L R a j).fst) (path L R a j).fst ↔ true = false
      rw [drop_done]
      exact ⟨fun hbad => False.elim (lt_irrefl _ hbad), fun hbad => nomatch hbad⟩

theorem strict_schedule_iff (h : u ≠ v) (a : TreeN → Bool) :
    (∀ j, loss L R (move L R (a j) (path L R a j)) < loss L R (path L R a j)) ↔
      ∀ j, a (TreeN.succ j) = !(a j) := by
  constructor
  · intro hs j
    exact (successor_strict L R h a j _).mp (hs _)
  · intro hs j
    cases j with
    | nil => exact first_strict L R h (a [])
    | cons c j =>
      cases c
      exact (successor_strict L R h a j _).mpr (hs j)

theorem coincident_means_stationary (h : u = v) (a : TreeN → Bool) (j : TreeN) :
    path L R a j = (u,v) := by
  induction j with
  | nil => rfl
  | cons c j ih =>
    rw [path,ih]
    cases a j
    · change (update L v,v) = (u,v)
      rw [← h,update_mean L]
    · change (u,update R u) = (u,v)
      rw [h,update_mean R]

end LocalStar.Rootless.SchurSchedule
