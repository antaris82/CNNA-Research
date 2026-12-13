module

public import LocalStar.ResponseGenesisLongitudinalSixCoordinates

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23aj4First (a b c : QStar) : Op four :=
  opAdd (opAdd (opSmul a b23ajW12) (opSmul b b23ajW23))
    (opSmul c b23ajW34)

def b23aj4Second (d e f : QStar) : Op four :=
  opAdd (opAdd (opSmul d b23aj2B12) (opSmul e b23aj2B13))
    (opSmul f b23aj2B23)

def b23aj4Six (a b c d e f : QStar) : Op four :=
  opAdd (b23aj4First a b c) (b23aj4Second d e f)

def b23aj4F13_23 (X : Op four) : QStar :=
  X (LV.leaf q1) (LV.leaf q3) +
    -X (LV.leaf q2) (LV.leaf q3)

def b23aj4F14_24 (X : Op four) : QStar :=
  X (LV.leaf q1) (LV.leaf q4) +
    -X (LV.leaf q2) (LV.leaf q4)

def b23aj4F24_34 (X : Op four) : QStar :=
  X (LV.leaf q2) (LV.leaf q4) +
    -X (LV.leaf q3) (LV.leaf q4)

theorem b23aj4_F13_23_zero :
    b23aj4F13_23 (opZero : Op four) = 𝟘 := by
  change (𝟘 : QStar) + -𝟘 = 𝟘
  rw [neg_zero, add_zero]

theorem b23aj4_F14_24_zero :
    b23aj4F14_24 (opZero : Op four) = 𝟘 := by
  change (𝟘 : QStar) + -𝟘 = 𝟘
  rw [neg_zero, add_zero]

theorem b23aj4_F24_34_zero :
    b23aj4F24_34 (opZero : Op four) = 𝟘 := by
  change (𝟘 : QStar) + -𝟘 = 𝟘
  rw [neg_zero, add_zero]

theorem b23aj4_first_zero_of_six_zero
    (a b c d e f : QStar)
    (hd : d = 𝟘) (he : e = 𝟘) (hf : f = 𝟘)
    (h : b23aj4Six a b c d e f = (opZero : Op four)) :
    b23aj4First a b c = (opZero : Op four) := by
  funext u
  funext v
  have hh := congrArg (fun X : Op four => X u v) h
  change ((a * b23ajW12 u v + b * b23ajW23 u v) +
      c * b23ajW34 u v) +
      ((d * b23aj2B12 u v + e * b23aj2B13 u v) +
        f * b23aj2B23 u v) = 𝟘 at hh
  simp only [hd, he, hf, zero_mul, add_zero] at hh
  change ((a * b23ajW12 u v + b * b23ajW23 u v) +
      c * b23ajW34 u v) = 𝟘
  exact hh

theorem b23aj4_six_independent_of_triangular_evaluations
    (a b c d e f p q r s t : QStar)
    (hp : p ≠ 𝟘) (hq : q ≠ 𝟘) (hr : r ≠ 𝟘)
    (h14 : b23aj4F14_24 (b23aj4Six a b c d e f) = e * p)
    (h13 : b23aj4F13_23 (b23aj4Six a b c d e f) = d * q + e * s)
    (h24 : b23aj4F24_34 (b23aj4Six a b c d e f) = e * t + f * r)
    (h : b23aj4Six a b c d e f = (opZero : Op four)) :
    a = 𝟘 ∧ b = 𝟘 ∧ c = 𝟘 ∧ d = 𝟘 ∧ e = 𝟘 ∧ f = 𝟘 := by
  have hz14 := congrArg b23aj4F14_24 h
  rw [h14, b23aj4_F14_24_zero] at hz14
  have he : e = 𝟘 := by
    have hprod : p * e = 𝟘 := by
      rw [mul_comm p e]
      exact hz14
    exact eq_zero_of_mul_eq_zero' hp hprod
  have hz13 := congrArg b23aj4F13_23 h
  rw [h13, b23aj4_F13_23_zero, he, zero_mul, add_zero] at hz13
  have hd : d = 𝟘 := by
    have hprod : q * d = 𝟘 := by
      rw [mul_comm q d]
      exact hz13
    exact eq_zero_of_mul_eq_zero' hq hprod
  have hz24 := congrArg b23aj4F24_34 h
  rw [h24, b23aj4_F24_34_zero, he, zero_mul, zero_add] at hz24
  have hf : f = 𝟘 := by
    have hprod : r * f = 𝟘 := by
      rw [mul_comm r f]
      exact hz24
    exact eq_zero_of_mul_eq_zero' hr hprod
  have hfirst := b23aj4_first_zero_of_six_zero a b c d e f hd he hf h
  have habc := b23aj_three_independent a b c hfirst
  exact ⟨habc.1, habc.2.1, habc.2.2, hd, he, hf⟩

end PLie
end LocalStar
