import Foundation.ListSums

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

def a01Square (x : QStar) : QStar := x*x

theorem a01_square_mul (x y : QStar) :
    a01Square (x*y) = a01Square x * a01Square y := by
  unfold a01Square
  rw [← mul_assoc (x*y) x y, mul_right_comm x y x, mul_assoc (x*x) y y]

def a01Geom (z : QStar) : TreeN → QStar
  | [] => 𝟘
  | _ :: n => 𝟙 + z * a01Geom z n

def a01Pow (z : QStar) : TreeN → QStar
  | [] => 𝟙
  | _ :: n => z * a01Pow z n

theorem a01_geom_product (z : QStar) (n : TreeN) :
    (𝟙 + -z) * a01Geom z n = 𝟙 + -a01Pow z n := by
  induction n with
  | nil => rw [a01Geom, a01Pow, mul_zero, add_neg_cancel]
  | cons cN n ih =>
    rw [a01Geom, a01Pow, left_distrib, mul_one, mul_left_comm (𝟙 + -z) z, ih,
      left_distrib, mul_one, mul_neg, add_assoc (𝟙 : QStar) (-z), ← add_assoc (-z) z, neg_add_cancel, zero_add]

theorem a01_geom_closed (z : QStar) (n : TreeN) (h : (𝟙 + -z : QStar) ≠ 𝟘) :
    a01Geom z n = inv (𝟙 + -z) * (𝟙 + -a01Pow z n) := by
  rw [← a01_geom_product, ← mul_assoc, inv_mul_cancel' h, one_mul]

end LocalStar.Rootless
