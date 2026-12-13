import Foundation.OrderEstimates

open CSR CRing TField TOField

namespace LocalStar
namespace Rootless

def omegaRationalMidpoint (a b : QStar) : QStar :=
  a + inv (𝟙 + 𝟙) * (b + -a)

theorem omegaRationalHalf_double (x : QStar) :
    inv (𝟙 + 𝟙) * x + inv (𝟙 + 𝟙) * x = x := by
  rw [← LocalStar.two_mul', ← mul_assoc,
    LocalStar.mul_inv_self (LocalStar.two_ne_zero' (K := QStar)), one_mul]

theorem omegaRationalMidpoint_left (a b : QStar) :
    a + -omegaRationalMidpoint a b = -(inv (𝟙 + 𝟙) * (b + -a)) := by
  unfold omegaRationalMidpoint
  rw [neg_add, ← add_assoc, add_neg_cancel, zero_add]

theorem omegaRationalMidpoint_right (a b : QStar) :
    omegaRationalMidpoint a b + -b = -(inv (𝟙 + 𝟙) * (b + -a)) := by
  let q : QStar := inv (𝟙 + 𝟙) * (b + -a)
  have hq : q + q = b + -a := omegaRationalHalf_double (b + -a)
  have hb : (a + q) + q = b := by
    rw [add_assoc, hq, add_comm a (b + -a), LocalStar.sub_add_cancel']
  change (a + q) + -b = -q
  rw [← hb, neg_add, ← add_assoc, add_neg_cancel, zero_add]

theorem omegaRationalMidpoint_energy (a b : QStar) :
    (a + -omegaRationalMidpoint a b) * (a + -omegaRationalMidpoint a b) +
      (omegaRationalMidpoint a b + -b) * (omegaRationalMidpoint a b + -b) =
        inv (𝟙 + 𝟙) * ((a + -b) * (a + -b)) := by
  let x : QStar := -(inv (𝟙 + 𝟙) * (b + -a))
  have hleft : a + -omegaRationalMidpoint a b = x := omegaRationalMidpoint_left a b
  have hright : omegaRationalMidpoint a b + -b = x := omegaRationalMidpoint_right a b
  have hsum : a + -b = x + x := by
    rw [← CRing.sub_add_sub a (omegaRationalMidpoint a b) b, hleft, hright]
  have hsq : (x + x) * (x + x) = (𝟙 + 𝟙) * (x * x + x * x) := by
    rw [right_distrib, left_distrib, left_distrib, LocalStar.two_mul']
  rw [hleft, hright, hsum, hsq,
    LocalStar.inv_mul_mul_self (LocalStar.two_ne_zero' (K := QStar))]

theorem omegaRationalMidpoint_lowerBound (a b M : QStar)
    (h : (a + -b) * (a + -b) ≤ (𝟙 + 𝟙) * M) :
    inv (𝟙 + 𝟙) * ((a + -b) * (a + -b)) ≤ M := by
  have hpos : (𝟘 : QStar) < 𝟙 + 𝟙 := by
    have hh := TOField.add_lt_add_of_lt_of_le
      (TOField.zero_lt_one (K := QStar)) (TOField.zero_le_one (K := QStar))
    rw [zero_add] at hh
    exact hh
  have h := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.inv_pos hpos)) h
  rw [LocalStar.inv_mul_mul_self (LocalStar.two_ne_zero' (K := QStar))] at h
  exact h

theorem omegaRationalMidpoint_min (a b z : QStar) :
    (a + -omegaRationalMidpoint a b) * (a + -omegaRationalMidpoint a b) +
      (omegaRationalMidpoint a b + -b) * (omegaRationalMidpoint a b + -b) ≤
        (a + -z) * (a + -z) + (z + -b) * (z + -b) := by
  rw [omegaRationalMidpoint_energy]
  apply omegaRationalMidpoint_lowerBound
  have h := LocalStar.Energy.edge_upper (-(z + -b)) (a + -z)
  rw [neg_neg, neg_mul_neg, ← left_distrib, CRing.sub_add_sub] at h
  exact h

end Rootless
end LocalStar
