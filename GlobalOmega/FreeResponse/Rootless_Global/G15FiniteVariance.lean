import Foundation.OrderEstimates
import Foundation.ListSums

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- The purely algebraic finite-star calculation uses only the shared NumberFoundation.

theorem omegaFiniteSumOnes {α : Type} : (L : List α) →
    sumL L (fun _ => (𝟙 : QStar)) = natCast (countL L)
  | [] => rfl
  | _ :: L => by
      show 𝟙 + sumL L (fun _ => (𝟙 : QStar)) =
        𝟙 + natCast (countL L)
      rw [omegaFiniteSumOnes L]

theorem omegaFiniteSumConstant {α : Type} (L : List α) (m : QStar) :
    sumL L (fun _ => m) = natCast (countL L) * m := by
  calc
    sumL L (fun _ => m) = sumL L (fun _ => m * 𝟙) := by
      apply sumL_congr
      intro _ _
      rw [mul_one]
    _ = m * sumL L (fun _ => (𝟙 : QStar)) := sumL_mul_left L m _
    _ = natCast (countL L) * m := by
      rw [omegaFiniteSumOnes]
      exact mul_comm _ _

theorem omegaFiniteCountPositive {α : Type} (L : List α)
    (hne : ∃ c, InL c L) :
    𝟘 < (natCast (countL L) : QStar) := by
  cases L with
  | nil =>
      obtain ⟨c, hc⟩ := hne
      exact hc.elim
  | cons c cs =>
      change 𝟘 < (𝟙 : QStar) + natCast (countL cs)
      have h := add_le_add_left (𝟙 : QStar) (natCast_nonneg (countL cs))
      rw [add_zero] at h
      exact lt_of_lt_of_le (TOField.zero_lt_one (K := QStar)) h

def omegaFiniteMean {α : Type} (L : List α) (a : α → QStar) : QStar :=
  inv (natCast (countL L)) * sumL L a

theorem omegaFiniteMean_balance {α : Type} (L : List α)
    (hne : ∃ c, InL c L) (a : α → QStar) :
    sumL L (fun c => omegaFiniteMean L a + -a c) = 𝟘 := by
  have hn : (natCast (countL L) : QStar) ≠ 𝟘 :=
    (ne_of_lt (omegaFiniteCountPositive L hne)).symm
  have hm : natCast (countL L) * omegaFiniteMean L a = sumL L a := by
    unfold omegaFiniteMean
    rw [← mul_assoc, LocalStar.mul_inv_self hn, one_mul]
  have hc : sumL L (fun _ => omegaFiniteMean L a) = sumL L a := by
    rw [omegaFiniteSumConstant, hm]
  rw [sumL_sub, hc, add_neg_cancel]

theorem omegaSquareShift (a m z : QStar) :
    (z + -a) * (z + -a) =
      (m + -a) * (m + -a) + (z + -m) * (z + -m) +
        (𝟙 + 𝟙) * ((z + -m) * (m + -a)) := by
  have hs : (z + -m) + (m + -a) = z + -a :=
    CRing.sub_add_sub z m a
  calc
    (z + -a) * (z + -a) =
        ((z + -m) + (m + -a)) * ((z + -m) + (m + -a)) :=
      congrArg (fun t : QStar => t * t) hs.symm
    _ = (z + -m) * (z + -m) +
          (𝟙 + 𝟙) * ((z + -m) * (m + -a)) +
            (m + -a) * (m + -a) := add_mul_self _ _
    _ = (m + -a) * (m + -a) + (z + -m) * (z + -m) +
          (𝟙 + 𝟙) * ((z + -m) * (m + -a)) := by
      rw [add_comm ((z + -m) * (z + -m) +
          (𝟙 + 𝟙) * ((z + -m) * (m + -a))) ((m + -a) * (m + -a)),
        ← add_assoc]

theorem omegaFiniteVarianceDecomposition {α : Type}
    (L : List α) (a : α → QStar) (m z : QStar) :
    sumL L (fun c => (z + -a c) * (z + -a c)) =
      sumL L (fun c => (m + -a c) * (m + -a c)) +
        sumL L (fun _ => (z + -m) * (z + -m)) +
          (𝟙 + 𝟙) * ((z + -m) * sumL L (fun c => m + -a c)) := by
  calc
    sumL L (fun c => (z + -a c) * (z + -a c)) =
      sumL L (fun c =>
        (m + -a c) * (m + -a c) + (z + -m) * (z + -m) +
          (𝟙 + 𝟙) * ((z + -m) * (m + -a c))) := by
        apply sumL_congr
        intro c _
        exact omegaSquareShift (a c) m z
    _ = _ := by
      have hcross :
          sumL L (fun c => (𝟙 + 𝟙) * ((z + -m) * (m + -a c))) =
            (𝟙 + 𝟙) * ((z + -m) * sumL L (fun c => m + -a c)) := by
        calc
          sumL L (fun c => (𝟙 + 𝟙) * ((z + -m) * (m + -a c))) =
              (𝟙 + 𝟙) * sumL L (fun c => (z + -m) * (m + -a c)) :=
            sumL_mul_left L (𝟙 + 𝟙) _
          _ = _ := by rw [sumL_mul_left]
      rw [sumL_add, sumL_add, hcross]

theorem omegaFiniteVariance_min {α : Type}
    (L : List α) (a : α → QStar) (m z : QStar)
    (hmean : sumL L (fun c => m + -a c) = 𝟘) :
    sumL L (fun c => (m + -a c) * (m + -a c)) ≤
      sumL L (fun c => (z + -a c) * (z + -a c)) := by
  have hd := omegaFiniteVarianceDecomposition L a m z
  simp only [hmean, mul_zero, add_zero] at hd
  rw [hd]
  have hp : 𝟘 ≤ sumL L (fun _ => (z + -m) * (z + -m)) :=
    sumL_nonneg (fun _ _ => mul_self_nonneg _)
  have hle := add_le_add_left
    (sumL L (fun c => (m + -a c) * (m + -a c))) hp
  rw [add_zero] at hle
  exact hle

theorem omegaFiniteMean_min {α : Type} (L : List α)
    (hne : ∃ c, InL c L) (a : α → QStar) (z : QStar) :
    sumL L (fun c =>
      (omegaFiniteMean L a + -a c) * (omegaFiniteMean L a + -a c)) ≤
    sumL L (fun c => (z + -a c) * (z + -a c)) :=
  omegaFiniteVariance_min L a (omegaFiniteMean L a) z
    (omegaFiniteMean_balance L hne a)

theorem omegaFiniteMean_unique {α : Type} (L : List α)
    (hne : ∃ c, InL c L) (a : α → QStar) (z : QStar)
    (hopt : sumL L (fun c => (z + -a c) * (z + -a c)) ≤
      sumL L (fun c =>
        (omegaFiniteMean L a + -a c) * (omegaFiniteMean L a + -a c))) :
    z = omegaFiniteMean L a := by
  let m := omegaFiniteMean L a
  have hd := omegaFiniteVarianceDecomposition L a m z
  have hb : sumL L (fun c => m + -a c) = 𝟘 :=
    omegaFiniteMean_balance L hne a
  simp only [hb, mul_zero, add_zero] at hd
  have hz : sumL L (fun _ => (z + -m) * (z + -m)) = 𝟘 := by
    have hle : sumL L (fun _ => (z + -m) * (z + -m)) ≤ 𝟘 := by
      let base := sumL L (fun c => (m + -a c) * (m + -a c))
      let extra := sumL L (fun _ => (z + -m) * (z + -m))
      have hcancel : (base + extra) + -base = extra := by
        rw [add_assoc, add_comm extra (-base), ← add_assoc,
          add_neg_cancel, zero_add]
      have hh := add_le_add_right (-base) hopt
      change (sumL L (fun c => (z + -a c) * (z + -a c))) + -base ≤
        base + -base at hh
      rw [hd, hcancel, add_neg_cancel] at hh
      exact hh
    exact TOField.le_antisymm hle
      (sumL_nonneg (fun _ _ => mul_self_nonneg _))
  obtain ⟨c, hc⟩ := hne
  have hzero := sumL_eq_zero_nonneg
    (fun _ _ => mul_self_nonneg (z + -m)) hz c hc
  have hdiff : z + -m = 𝟘 := eq_zero_of_mul_self_eq_zero hzero
  exact (LocalStar.sub_eq_zero_iff z m).mp hdiff

end Rootless
end LocalStar
