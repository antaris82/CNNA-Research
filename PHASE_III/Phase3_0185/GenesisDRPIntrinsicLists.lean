import Phase3_0183.GenesisDRPStationaryPort

namespace LocalStar.Rootless

theorem ff_drp_count_nil {α : Type} : LocalStar.countL ([] : List α) = TreeN.zero := rfl

theorem ff_drp_count_cons {α : Type} (a : α) (xs : List α) :
    LocalStar.countL (a :: xs) = TreeN.succ (LocalStar.countL xs) := rfl

def ffDRPRepeat {α : Type} (a : α) : TreeN → List α
    | [] => []
    | _ :: n => a :: ffDRPRepeat a n

theorem ff_drp_repeat_succ {α : Type} (a : α) (n : TreeN) :
    ffDRPRepeat a (TreeN.succ n) = a :: ffDRPRepeat a n := rfl

theorem ff_drp_repeat_count {α : Type} (a : α) (n : TreeN) :
    LocalStar.countL (ffDRPRepeat a n) = n := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        change TreeN.succ (LocalStar.countL (ffDRPRepeat a n)) = TreeN.succ n
        rw [ih]

theorem ff_drp_repeat_append {α : Type} (a : α) (n : TreeN) :
    ffDRPRepeat a (TreeN.succ n) = ffDRPRepeat a n ++ [a] := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        change a :: ffDRPRepeat a (TreeN.succ n) = (a :: ffDRPRepeat a n) ++ [a]
        rw [ih]; rfl

theorem ff_drp_append_split {α : Type} (a b c d : List α)
    (h : a ++ b = c ++ d) (hc : LocalStar.countL a = LocalStar.countL c) : a = c ∧ b = d := by
    induction a generalizing c with
    | nil =>
        cases c with
        | nil => exact ⟨rfl,h⟩
        | cons x xs => exact (TreeN.succ_ne_zero _ hc.symm).elim
    | cons x xs ih =>
        cases c with
        | nil => exact (TreeN.succ_ne_zero _ hc).elim
        | cons y ys =>
            obtain ⟨hxy,ht⟩ := List.cons.inj h
            obtain ⟨ha,hb⟩ := ih ys ht (TreeN.succ_injective hc)
            exact ⟨by rw [hxy,ha],hb⟩

end LocalStar.Rootless
#print axioms LocalStar.Rootless.ff_drp_count_nil
#print axioms LocalStar.Rootless.ff_drp_count_cons
#print axioms LocalStar.Rootless.ffDRPRepeat
#print axioms LocalStar.Rootless.ff_drp_repeat_succ
#print axioms LocalStar.Rootless.ff_drp_repeat_count
#print axioms LocalStar.Rootless.ff_drp_repeat_append
#print axioms LocalStar.Rootless.ff_drp_append_split
