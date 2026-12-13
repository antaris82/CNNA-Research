import Rootless_Global.G690HaarSpectralCounting

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def r185FiniteHaarRate (q k d : TreeN) : QStar :=
  omegaWordLevelCount q (TreeN.succ k) * inv (r181WeightSum q d)

theorem r185FiniteHaarRate_scaled (q k d : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hd : r181WeightSum q d ≠ 𝟘) :
    (𝟙 + -omegaSectorCylinderWeight q d) * r185FiniteHaarRate q k d = omegaHaarEnergyRate q k := by
  have h := r181WeightSum_closed q d hq
  unfold r185FiniteHaarRate omegaHaarEnergyRate
  change (𝟙 + -omegaSectorCylinderWeight q d) * ((natCast q * omegaWordLevelCount q k) * inv (r181WeightSum q d)) = _
  let Q : QStar := natCast q
  let W := omegaSectorCylinderWeight q d
  let C := omegaWordLevelCount q k
  let S := r181WeightSum q d
  calc
    (𝟙 + -W) * ((Q*C)*inv S) = ((Q*(𝟙 + -W))*C)*inv S := by
      rw [← mul_assoc (𝟙 + -W) (Q*C) (inv S),← mul_assoc (𝟙 + -W) Q C,mul_comm (𝟙 + -W) Q]
    _ = ((Q + -𝟙)*S*C)*inv S := by rw [show Q*(𝟙 + -W) = (Q + -𝟙)*S from h.symm]
    _ = (Q + -𝟙)*C := by
      rw [mul_assoc (Q + -𝟙) S C,mul_comm S C,mul_assoc (Q + -𝟙) (C*S) (inv S),mul_assoc C S,
        TField.mul_inv_cancel' hd,mul_one]

theorem r185LayerResistance_pos (q d : TreeN) (hq : (𝟘 : QStar) < natCast q) (hd : TreeN.PathLT TreeN.zero d) :
    (𝟘 : QStar) < r181WeightSum q d := by
  have hn (n : TreeN) : (𝟘 : QStar) ≤ r181WeightSum q n := by
    induction n with
    | nil => exact le_refl _
    | cons c n ih =>
      change (𝟘 : QStar) ≤ r181WeightSum q n + omegaSectorCylinderWeight q n
      have h := add_le_add ih (omegaSectorCylinderWeight_nonneg q hq n)
      rw [zero_add] at h
      exact h
  cases d with
  | nil => exact False.elim (TreeN.lt_irrefl _ hd)
  | cons c d =>
    change (𝟘 : QStar) < r181WeightSum q d + omegaSectorCylinderWeight q d
    exact lt_of_lt_of_le (omegaSectorCylinderWeight_pos q hq d) (by
      have h := add_le_add_right (omegaSectorCylinderWeight q d) (hn d)
      rw [zero_add] at h
      exact h)

theorem r185FiniteHaarRate_depth (q k d : TreeN) (hq : (𝟘 : QStar) < natCast q) (hd : TreeN.PathLT TreeN.zero d) :
    (𝟙 + -omegaSectorCylinderWeight q d) * r185FiniteHaarRate q k d = omegaHaarEnergyRate q k :=
  r185FiniteHaarRate_scaled q k d hq (ne_zero_of_pos (r185LayerResistance_pos q d hq hd))

end Rootless
end LocalStar
