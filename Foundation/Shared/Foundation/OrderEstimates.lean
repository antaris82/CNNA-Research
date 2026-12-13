module

public import Foundation.Algebra

@[expose] public section

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Energy

theorem rearr6 (Q P T : QStar) : Q + P + -T + (Q + T + P) = Q + Q + (P + P) := by
  rw [add_right_comm Q T P, add_add_add_comm (Q + P) (-T) (Q + P) T, neg_add_cancel, add_zero,
    add_add_add_comm Q P Q P]

/-- `(q − p)² = q² + p² − 2pq`. -/
theorem sq_sub_eq (p q : QStar) :
    (q + -p) * (q + -p) = q * q + p * p + -((𝟙 + 𝟙) * (p * q)) := by
  rw [add_mul_self, neg_mul_neg, mul_neg, mul_neg, mul_comm q p]
  exact add_right_comm _ _ _

theorem abs_le_of_sq_le {a e : QStar} (he : 𝟘 ≤ e) (h : a * a ≤ e * e) : abs a ≤ e := by
  match lt_or_le e (abs a) with
  | Or.inr hle => exact hle
  | Or.inl hlt =>
    have hA : abs a * abs a = a * a := by
      rw [← abs_mul, abs_of_nonneg (nonneg_of_zero_le (mul_self_nonneg a))]
    have h1 : 𝟘 < abs a + -e := by
      have h := add_lt_add_right (-e) hlt
      rw [add_neg_cancel] at h
      exact h
    have h2 : 𝟘 < abs a + e := lt_of_lt_of_le (lt_of_le_of_lt he hlt) (by
      have h := add_le_add_left (abs a) he
      rw [add_zero] at h
      exact h)
    have h3 := mul_pos h1 h2
    have e3 : (abs a + -e) * (abs a + e) = abs a * abs a + -(e * e) := by
      rw [right_distrib, left_distrib, left_distrib, neg_mul, neg_mul, mul_comm e (abs a)]
      rw [← add_assoc (abs a * abs a + abs a * e) (-(abs a * e)), add_assoc (abs a * abs a),
        add_neg_cancel, add_zero]
    rw [e3, hA] at h3
    have h4 := add_le_add_right (-(e * e)) h
    rw [add_neg_cancel] at h4
    exact absurd h3 (not_lt_of_le h4)

/-- **Edge inequality, upper form**: `(q − p)² ≤ 2q² + 2p²`. -/
theorem edge_upper (p q : QStar) :
    (q + -p) * (q + -p) ≤ (𝟙 + 𝟙) * (q * q) + (𝟙 + 𝟙) * (p * p) := by
  have h : (q + -p) * (q + -p) + (q + p) * (q + p) = (𝟙 + 𝟙) * (q * q) + (𝟙 + 𝟙) * (p * p) := by
    rw [sq_sub_eq, add_mul_self, mul_comm q p, two_mul' (q * q), two_mul' (p * p)]
    exact rearr6 _ _ _
  rw [← h]
  have h2 := add_le_add_left ((q + -p) * (q + -p)) (mul_self_nonneg (q + p))
  rw [add_zero] at h2
  exact h2

end Energy
end LocalStar
end
