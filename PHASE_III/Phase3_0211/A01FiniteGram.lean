import Foundation.ListSums
import Rootless_Global.G215RationalLayerRecursion
-- CL-28 (claim 38ab7be07f284e9390c8c3e56f9059b6): accepted candidate A01FiniteGram.lean, body verbatim.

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

theorem a01_geom_native_resistance (z : QStar) (n : TreeN) :
    z * a01Geom z n = omegaRationalLayerResistance z n := by
  induction n with
  | nil => rw [a01Geom, omegaRationalLayerResistance, mul_zero]
  | cons c n ih =>
    rw [a01Geom, omegaRationalLayerResistance, ih]

theorem a01_geom_product (z : QStar) (n : TreeN) :
    (𝟙 + -z) * a01Geom z n = 𝟙 + -omegaRationalLayerPower z n := by
  induction n with
  | nil => rw [a01Geom, omegaRationalLayerPower, mul_zero, add_neg_cancel]
  | cons cN n ih =>
    rw [a01Geom, omegaRationalLayerPower, left_distrib, mul_one, mul_left_comm (𝟙 + -z) z, ih,
      left_distrib, mul_one, mul_neg, add_assoc (𝟙 : QStar) (-z), ← add_assoc (-z) z, neg_add_cancel, zero_add]

theorem a01_geom_closed (z : QStar) (n : TreeN) (h : (𝟙 + -z : QStar) ≠ 𝟘) :
    a01Geom z n = inv (𝟙 + -z) * (𝟙 + -omegaRationalLayerPower z n) := by
  rw [← a01_geom_product, ← mul_assoc, inv_mul_cancel' h, one_mul]

end LocalStar.Rootless
