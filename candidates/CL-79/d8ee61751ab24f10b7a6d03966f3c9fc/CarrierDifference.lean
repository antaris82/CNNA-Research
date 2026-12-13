import Foundation.RealListSums

open CSR CRing TField TOField FinSum ListOps TreeR

namespace LocalStar.SComplex

variable {α : Type} [DecidableEq α]

theorem sumRL_le_carrier_diff_nonneg {l m : List α} (hl : NodupL l) (hm : NodupL m) {f : α → TreeR QStar}
    (hz : ∀ x, InL x l → ¬ InL x m → f x = 𝟘) (hf : ∀ x, InL x m → ¬ InL x l → 𝟘 ≤ f x) :
    sumRL l f ≤ sumRL m f := by
  have e1 : sumRL l f = sumRL l (fun x => sumRL m (fun y => TreeR.ofQ (pt x y) * f y)) :=
    sumRL_congr _ fun x hx => by
      rw [sumRL_pt hm]
      cases e : memB x m with
      | true => rw [ind_true, TreeR.ofQ_one, one_mul]
      | false => rw [ind_false, TreeR.ofQ_zero, zero_mul, hz x hx ((memB_false_iff x m).mp e)]
  rw [e1, sumRL_swap]
  refine sumRL_le _ fun y hy => ?_
  rw [sumRL_congr (g := fun x => TreeR.ofQ (pt y x) * f y) _ (fun x _ => by rw [pt_comm]),
    sumRL_pt hl]
  cases e : memB y l with
  | true => rw [ind_true, TreeR.ofQ_one, one_mul]; exact TreeR.le_refl _
  | false =>
    rw [ind_false, TreeR.ofQ_zero, zero_mul]
    exact hf y hy ((memB_false_iff y l).mp e)

end LocalStar.SComplex
