import Phase3_0094.AdaptiveGreenBudget

open CSR CRing TField TOField FinSum ListOps
namespace LocalStar.Rootless
open Energy

def p3csGreenIncrement (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u v : Word (Child q)) (i j : Child q) : QStar :=
  r182GreenDensity q hq (TreeN.succ n) (i::u) (j::v) + -r182GreenDensity q hq n u v

theorem p3cs_green_increment_formula (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u v : Word (Child q)) (hu : Word.depth u = n) (i j : Child q) :
    p3csGreenIncrement q n hq u v i j = if u = v then p3cpGreenSplitIncrement q i j else 𝟘 := by
  unfold p3csGreenIncrement
  by_cases h : u = v
  · subst v
    rw [ite_eq_left (show u = u from rfl),p3cp_green_split_actual q n hq u hu i j,
      add_comm (r182GreenDensity q hq n u u),add_assoc,add_neg_cancel,add_zero]
  · rw [ite_eq_right h,p3cq_green_split_off q n hq u v hu h i j,add_neg_cancel]

theorem p3cs_green_increment_row_zero (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u v : Word (Child q)) (hu : Word.depth u = n) (i : Child q) :
    sumC q (p3csGreenIncrement q n hq u v i) = 𝟘 := by
  rw [sumC_congr (p3cs_green_increment_formula q n hq u v hu i)]
  by_cases h : u = v
  · rw [sumC_congr (g := p3cpGreenSplitIncrement q i) (fun j => by rw [ite_eq_left h])]
    exact p3cp_green_split_row_zero q i
  · rw [sumC_congr (g := fun _ => 𝟘) (fun j => by rw [ite_eq_right h]),sumC_zero]

theorem p3cs_green_coarse_orthogonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u v : Word (Child q)) (hu : Word.depth u = n) (f : Child q → QStar) (m : QStar) :
    m * sumC q (fun i => sumC q (fun j => f i * p3csGreenIncrement q n hq u v i j)) = 𝟘 := by
  rw [sumC_congr (g := fun _ => 𝟘) (fun i => by
    rw [sumC_mul_left,p3cs_green_increment_row_zero q n hq u v hu i,mul_zero]),sumC_zero,mul_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3csGreenIncrement
#print axioms LocalStar.Rootless.p3cs_green_increment_formula
#print axioms LocalStar.Rootless.p3cs_green_increment_row_zero
#print axioms LocalStar.Rootless.p3cs_green_coarse_orthogonal
