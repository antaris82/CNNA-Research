import Phase3_0185.GenesisDRPIntrinsicLists
import Phase3_0152.PrimitiveWordSupport

namespace LocalStar.Rootless

theorem ff_drp_night_repeat_reverse {α : Type} (a : α) (n : TreeN) :
    (ffDRPRepeat a n).reverse = ffDRPRepeat a n := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        change (a :: ffDRPRepeat a n).reverse = ffDRPRepeat a (TreeN.succ n)
        rw [List.reverse_cons,ih,ff_drp_repeat_append]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.ff_drp_night_repeat_reverse
