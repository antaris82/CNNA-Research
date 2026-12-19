import TreeNumbers.PathIntegers
import LocalStar.InformationFibers

open CSR CRing
namespace LocalStar.ShiftRecordDraft

abbrev Occupancy := Bool × Bool
abbrev State := TreeZ × Occupancy

def dark : Occupancy := (false, false)

def advance (x : State) : State := (x.1 + 𝟙, x.2)

def retreat (x : State) : State := (x.1 + -𝟙, x.2)

theorem retreat_advance (x : State) : retreat (advance x) = x := by
  cases x with
  | mk z b =>
    change ((z + 𝟙) + -𝟙, b) = (z, b)
    rw [add_assoc, add_neg_cancel, add_zero]

theorem advance_retreat (x : State) : advance (retreat x) = x := by
  cases x with
  | mk z b =>
    change ((z + -𝟙) + 𝟙, b) = (z, b)
    rw [add_assoc, neg_add_cancel, add_zero]

def read (x : State) : Occupancy := if TreeZ.NonNeg x.1 then x.2 else dark

def initial (b : Occupancy) : State := (-𝟙, b)

theorem initial_dark (b : Occupancy) : read (initial b) = dark := by
  have h : ¬ TreeZ.NonNeg (-𝟙 : TreeZ) := by
    intro h
    change TreeN.one = TreeN.zero at h
    cases h
  unfold read initial
  exact ite_eq_right h

def after (n : TreeN) (b : Occupancy) : State := (TreeZ.ofN n, b)

theorem first_tick (b : Occupancy) : advance (initial b) = after TreeN.zero b := by
  change ((-𝟙 : TreeZ) + 𝟙, b) = (TreeZ.ofN TreeN.zero, b)
  rw [neg_add_cancel, TreeZ.ofN_zero]

theorem after_step (n : TreeN) (b : Occupancy) : advance (after n b) = after (n + TreeN.one) b := by
  change (TreeZ.ofN n + 𝟙, b) = (TreeZ.ofN (n + TreeN.one), b)
  rw [TreeZ.ofN_add, TreeZ.ofN_one]

theorem after_read (n : TreeN) (b : Occupancy) : read (after n b) = b := by
  unfold read after
  exact ite_eq_left (TreeZ.nonNeg_ofN n)

def oneToken (b : Occupancy) : Prop := b.1 ≠ b.2

theorem one_token_persistent (n : TreeN) (b : Occupancy) (h : oneToken b) :
    oneToken (read (after n b)) := by
  rw [after_read]
  exact h

def dark_collision : Info.Collision (fun b : Occupancy => read (initial b))
    (fun b => read (advance (initial b))) := by
  refine ⟨(true, false), (false, true), ?_, ?_⟩
  · rw [initial_dark, initial_dark]
  · intro h
    rw [first_tick, first_tick, after_read, after_read] at h
    have he := congrArg Prod.fst h
    cases he

theorem double_token_persistent (n : TreeN) : read (after n (true, true)) = (true, true) :=
  after_read n (true, true)

end LocalStar.ShiftRecordDraft
