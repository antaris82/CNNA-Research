import Phase3_0092.AdaptiveGreenSplit
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy PolyId

private def A : PE := PE.var TreeN.zero
private theorem squareCert : polyCheck ((A + -PE.one)*(A + -PE.one)) (A*A + -(A+A) + PE.one) = true := by decide +kernel
private theorem rowCert : polyCheck (A*A + -(A+A) + A) (A*(A + -PE.one)) = true := by decide +kernel

theorem p3cq_green_split_off (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u v : Word (Child q)) (hu : Word.depth u = n) (hne : u ≠ v) (i j : Child q) :
    r182GreenDensity q hq (TreeN.succ n) (i::u) (j::v) = r182GreenDensity q hq n u v := by
  have h : i::u ≠ j::v := fun e => hne (List.cons.inj e).2
  rw [r182GreenDensity_step q n hq i j u v hu,ite_eq_right h,ite_eq_right hne,neg_zero,add_zero,mul_zero,add_zero]

theorem p3cq_green_increment_square_row (q : TreeN) (i : Child q) :
    FinSum.sumC q (fun j => p3cpGreenSplitIncrement q i j * p3cpGreenSplitIncrement q i j) =
      natCast q * (natCast q + -𝟙) := by
  let a : QStar := natCast q
  have h (j : Child q) : p3cpGreenSplitIncrement q i j * p3cpGreenSplitIncrement q i j =
      FinSum.delta i (a*a + -(a+a)) j + 𝟙 := by
    unfold p3cpGreenSplitIncrement
    by_cases hj : j = i
    · subst j
      rw [FinSum.delta_self,FinSum.delta_self]
      exact polyCheck_sound (lookup [a]) squareCert
    · rw [FinSum.delta_ne _ hj,FinSum.delta_ne _ hj]
      simp only [zero_add,neg_mul_neg,one_mul]
  rw [FinSum.sumC_congr h,FinSum.sumC_add,FinSum.sumC_delta,LocalStar.sumC_const,mul_one]
  change a*a + -(a+a) + a = a*(a + -𝟙)
  exact polyCheck_sound (lookup [a]) rowCert

theorem p3cq_green_split_block_square (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (hu : Word.depth u = n) :
    FinSum.sumC q (fun i => FinSum.sumC q (fun j =>
      (r182GreenDensity q hq (TreeN.succ n) (i::u) (j::u) + -r182GreenDensity q hq n u u)*
      (r182GreenDensity q hq (TreeN.succ n) (i::u) (j::u) + -r182GreenDensity q hq n u u))) =
      natCast q * (natCast q * (natCast q + -𝟙)) := by
  have h (i j : Child q) : r182GreenDensity q hq (TreeN.succ n) (i::u) (j::u) +
      -r182GreenDensity q hq n u u = p3cpGreenSplitIncrement q i j := by
    rw [p3cp_green_split_actual q n hq u hu i j,
      add_comm (r182GreenDensity q hq n u u),add_assoc,add_neg_cancel,add_zero]
  rw [FinSum.sumC_congr (g := fun i => FinSum.sumC q (fun j => p3cpGreenSplitIncrement q i j * p3cpGreenSplitIncrement q i j))
    (fun i => FinSum.sumC_congr (fun j => by rw [h i j]))]
  rw [FinSum.sumC_congr (p3cq_green_increment_square_row q),LocalStar.sumC_const]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cq_green_split_off
#print axioms LocalStar.Rootless.p3cq_green_increment_square_row
#print axioms LocalStar.Rootless.p3cq_green_split_block_square
