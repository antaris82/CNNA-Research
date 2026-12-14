import Foundation.ListSums

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

def a01Square (x : QStar) : QStar := x*x

theorem a01_square_mul (x y : QStar) :
    a01Square (x*y) = a01Square x * a01Square y := by
  unfold a01Square
  rw [← mul_assoc (x*y) x y, mul_right_comm x y x, mul_assoc (x*x) y y]

def a01Geom (z : QStar) : Nat → QStar
  | 0 => 𝟘
  | n+1 => 𝟙 + z * a01Geom z n

def a01Pow (z : QStar) : Nat → QStar
  | 0 => 𝟙
  | n+1 => z * a01Pow z n

theorem a01_geom_product (z : QStar) (n : Nat) :
    (𝟙 + -z) * a01Geom z n = 𝟙 + -a01Pow z n := by
  induction n with
  | zero => rw [a01Geom, a01Pow, mul_zero, add_neg_cancel]
  | succ n ih =>
    rw [a01Geom, a01Pow, left_distrib, mul_one, mul_left_comm (𝟙 + -z) z, ih,
      left_distrib, mul_one, mul_neg, add_assoc (𝟙 : QStar) (-z), ← add_assoc (-z) z, neg_add_cancel, zero_add]

theorem a01_geom_closed (z : QStar) (n : Nat) (h : (𝟙 + -z : QStar) ≠ 𝟘) :
    a01Geom z n = inv (𝟙 + -z) * (𝟙 + -a01Pow z n) := by
  rw [← a01_geom_product, ← mul_assoc, inv_mul_cancel' h, one_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.a01_geom_closed
