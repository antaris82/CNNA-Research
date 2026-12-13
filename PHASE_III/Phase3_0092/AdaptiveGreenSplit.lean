import Rootless_Global.G696HaarCriticalGreenResistance
import Foundation.Algebra

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy

def p3cpGreenSplitIncrement (q : TreeN) (i j : Child q) : QStar :=
  FinSum.delta i (natCast q) j + -𝟙

theorem p3cp_green_split_row_zero (q : TreeN) (i : Child q) :
    FinSum.sumC q (p3cpGreenSplitIncrement q i) = 𝟘 := by
  unfold p3cpGreenSplitIncrement
  rw [FinSum.sumC_add,FinSum.sumC_delta,LocalStar.sumC_const,mul_neg,mul_one,add_neg_cancel]

theorem p3cp_green_split_actual (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (hu : Word.depth u = n) (i j : Child q) :
    r182GreenDensity q hq (TreeN.succ n) (i::u) (j::u) =
      r182GreenDensity q hq n u u + p3cpGreenSplitIncrement q i j := by
  rw [r182GreenDensity_step q n hq i j u u hu,ite_eq_left (show u = u from rfl),
    left_distrib,mul_neg,r182GreenWeight_same q n hq]
  unfold p3cpGreenSplitIncrement
  by_cases h : j = i
  · subst j
    rw [ite_eq_left (show i::u = i::u from rfl),r182GreenWeight_next q n hq,FinSum.delta_self]
  · have hn : i::u ≠ j::u := fun e => h (List.cons.inj e).1.symm
    rw [ite_eq_right hn,mul_zero,FinSum.delta_ne _ h]

theorem p3cp_green_split_row_mean (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (hu : Word.depth u = n) (i : Child q) :
    inv (natCast q) * FinSum.sumC q (fun j =>
      r182GreenDensity q hq (TreeN.succ n) (i::u) (j::u)) = r182GreenDensity q hq n u u := by
  rw [FinSum.sumC_congr (p3cp_green_split_actual q n hq u hu i),FinSum.sumC_add,
    LocalStar.sumC_const,p3cp_green_split_row_zero,add_zero,← mul_assoc,
    TField.inv_mul_cancel' (ne_zero_of_pos hq),one_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cpGreenSplitIncrement
#print axioms LocalStar.Rootless.p3cp_green_split_row_zero
#print axioms LocalStar.Rootless.p3cp_green_split_actual
#print axioms LocalStar.Rootless.p3cp_green_split_row_mean
