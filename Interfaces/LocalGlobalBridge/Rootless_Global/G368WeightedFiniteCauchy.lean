import Foundation.ListSums
import Foundation.OrderEstimates

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaWeightedSquare_sum {α : Type} (l : List α) (w f : α → QStar) (a : QStar) :
    sumL l (fun i => w i * ((f i + -a) * (f i + -a))) =
      sumL l (fun i => w i * (f i * f i)) + sumL l w * (a * a) +
        -(((𝟙 + 𝟙) * a) * sumL l (fun i => w i * f i)) := by
  have he : sumL l (fun i => w i * ((f i + -a) * (f i + -a))) =
      sumL l (fun i => w i * (f i * f i) + w i * (a * a) +
        -(((𝟙 + 𝟙) * a) * (w i * f i))) := by
    apply sumL_congr
    intro i _
    rw [Energy.sq_sub_eq a (f i), left_distrib, left_distrib, mul_neg]
    simp only [mul_comm, mul_left_comm]
  rw [he, sumL_add, sumL_add, sumL_mul_right, sumL_neg, sumL_mul_left]

theorem omegaWeightedCauchy {α : Type} (l : List α) (w f : α → QStar)
    (hw : ∀ i, InL i l → 𝟘 ≤ w i) :
    sumL l (fun i => w i * f i) * sumL l (fun i => w i * f i) ≤
      sumL l w * sumL l (fun i => w i * (f i * f i)) := by
  let W := sumL l w
  let S := sumL l (fun i => w i * f i)
  let T := sumL l (fun i => w i * (f i * f i))
  change S * S ≤ W * T
  have hW : 𝟘 ≤ W := sumL_nonneg hw
  cases lt_or_le (𝟘 : QStar) W with
  | inl hpos =>
    let a := inv W * S
    have ha : W * a = S := by
      change W * (inv W * S) = S
      rw [← mul_assoc, mul_inv_self (ne_zero_of_pos hpos), one_mul]
    have hn : 𝟘 ≤ sumL l (fun i => w i * ((f i + -a) * (f i + -a))) :=
      sumL_nonneg (fun i hi => mul_nonneg (hw i hi) (mul_self_nonneg _))
    rw [omegaWeightedSquare_sum] at hn
    change 𝟘 ≤ T + W * (a * a) + -(((𝟙 + 𝟙) * a) * S) at hn
    have h1 : W * (a * a) = a * S := by rw [← mul_assoc, ha, mul_comm S a]
    have h2 : ((𝟙 + 𝟙) * a) * S = a * S + a * S := by rw [mul_assoc, two_mul']
    rw [h1, h2, neg_add, ← add_assoc, add_assoc T, add_neg_cancel, add_zero] at hn
    have hh : a * S ≤ T := le_of_sub_nonneg hn
    have hp := mul_le_mul_of_nonneg_left hW hh
    rw [← mul_assoc, ha] at hp
    exact hp
  | inr hle =>
    have hzero : W = 𝟘 := le_antisymm hle hW
    have hs : S = 𝟘 := by
      apply sumL_eq_zero
      intro i hi
      rw [sumL_eq_zero_nonneg hw hzero i hi, zero_mul]
    rw [hs, hzero, zero_mul, zero_mul]
    exact le_refl _

theorem omegaWeightedIncrementCauchy {α : Type} (l : List α) (w d : α → QStar)
    (hw : ∀ i, InL i l → 𝟘 < w i) :
    sumL l d * sumL l d ≤ sumL l w * sumL l (fun i => inv (w i) * (d i * d i)) := by
  have h := omegaWeightedCauchy l w (fun i => inv (w i) * d i) (fun i hi => le_of_lt (hw i hi))
  have h1 : sumL l (fun i => w i * (inv (w i) * d i)) = sumL l d := by
    apply sumL_congr
    intro i hi
    rw [← mul_assoc, mul_inv_self (ne_zero_of_pos (hw i hi)), one_mul]
  have h2 : sumL l (fun i => w i * ((inv (w i) * d i) * (inv (w i) * d i))) =
      sumL l (fun i => inv (w i) * (d i * d i)) := by
    apply sumL_congr
    intro i hi
    rw [← mul_assoc (w i) (inv (w i) * d i) (inv (w i) * d i),
      ← mul_assoc (w i) (inv (w i)) (d i), mul_inv_self (ne_zero_of_pos (hw i hi)), one_mul]
    simp only [mul_assoc, mul_comm]
  rw [h1, h2] at h
  exact h

end Rootless
end LocalStar
