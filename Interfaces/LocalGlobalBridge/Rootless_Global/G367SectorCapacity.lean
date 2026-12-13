import Rootless_Global.G296BalancedShellCurrent
import Rootless_Global.G266PrimitiveSectorLevels
import Foundation.OrderEstimates

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCapacity_scaled_square (p x y : QStar) :
    p * ((x + y) * (x + y)) + (x + -(p * y)) * (x + -(p * y)) =
      (𝟙 + p) * (x * x + p * (y * y)) := by
  rw [add_mul_self x y, Energy.sq_sub_eq (p * y) x]
  have hc : p * ((𝟙 + 𝟙) * (x * y)) = (𝟙 + 𝟙) * ((p * y) * x) := by
    simp only [mul_comm, mul_left_comm]
  calc
    p * (x * x + (𝟙 + 𝟙) * (x * y) + y * y) +
        (x * x + (p * y) * (p * y) + -((𝟙 + 𝟙) * ((p * y) * x))) =
      (p * (x * x) + x * x) + (p * (y * y) + (p * y) * (p * y)) +
        (p * ((𝟙 + 𝟙) * (x * y)) + -((𝟙 + 𝟙) * ((p * y) * x))) := by
          rw [left_distrib, left_distrib]
          simp only [add_assoc, add_comm, add_left_comm]
    _ = (𝟙 + p) * (x * x + p * (y * y)) := by
      rw [hc, add_neg_cancel, add_zero, right_distrib, one_mul, left_distrib]
      simp only [mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem omegaCapacity_scaled_branch (p a b : QStar) :
    p * (a * a) ≤ (𝟙 + p) * ((a + -b) * (a + -b) + p * (b * b)) := by
  have he := omegaCapacity_scaled_square p (a + -b) b
  rw [add_assoc, neg_add_cancel, add_zero] at he
  rw [← he]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

theorem omegaCapacity_children_step (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : QStar) (f : Child q → QStar) :
    (natCast q + -𝟙) * (a * a) ≤
      FinSum.sumC q (fun c => (a + -f c) * (a + -f c) + (natCast q + -𝟙) * (f c * f c)) := by
  let p : QStar := natCast q + -𝟙
  have hp : 𝟙 + p = natCast (K := QStar) q := by
    dsimp only [p]
    rw [add_left_comm, add_neg_cancel, add_zero]
  have h := LocalStar.sumC_le q (f := fun _ => p * (a * a))
    (g := fun c => natCast q * ((a + -f c) * (a + -f c) + p * (f c * f c))) (fun c => by
      have h' := omegaCapacity_scaled_branch p a (f c)
      rw [hp] at h'
      exact h')
  rw [LocalStar.sumC_const, FinSum.sumC_mul_left] at h
  have hh := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos hq)) h
  rw [inv_mul_mul_self (ne_zero_of_pos hq), inv_mul_mul_self (ne_zero_of_pos hq)] at hh
  exact hh

def omegaSectorCapacityLevel (axis : TreeN) (root : OmegaNode axis) (q n : TreeN)
    (U : OmegaNode axis → QStar) (b : QStar) : QStar :=
  omegaWordLevelSum q n (fun w => (natCast q + -𝟙) *
    ((U (omegaSelectedWordNode axis root w) + -b) * (U (omegaSelectedWordNode axis root w) + -b)))

theorem omegaSectorCapacity_level_step (axis : TreeN) (root : OmegaNode axis)
    (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (U : OmegaNode axis → QStar) (b : QStar) :
    omegaSectorCapacityLevel axis root q n U b ≤
      omegaEnergyOn axis U (omegaSectorLevelEdges axis root q n) +
      omegaSectorCapacityLevel axis root q (TreeN.succ n) U b := by
  unfold omegaSectorCapacityLevel
  rw [omegaWordLevelSum_succ_front]
  unfold omegaEnergyOn omegaSectorLevelEdges
  rw [sumL_bindL, ← omegaSectorWords_sum, ← omegaSectorWords_sum, ← sumL_add]
  apply sumL_le
  intro w _
  rw [sectorSumMap, sumL_eq_sumList, ← FinSum.sumC_eq_fold]
  rw [← FinSum.sumC_add]
  have h := omegaCapacity_children_step q hq (U (omegaSelectedWordNode axis root w) + -b)
    (fun c => U (omegaSelectedWordNode axis root (c :: w)) + -b)
  apply le_trans h
  apply LocalStar.sumC_le
  intro c
  rw [CRing.sub_sub_sub_cancel]
  exact le_refl _

theorem omegaSectorCapacity_cut_bound (axis : TreeN) (root : OmegaNode axis)
    (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (U : OmegaNode axis → QStar) (b : QStar) :
    omegaSectorCapacityLevel axis root q TreeN.zero U b ≤
      omegaEnergyOn axis U (omegaSectorEdgeCut axis root q n) + omegaSectorCapacityLevel axis root q n U b := by
  induction n with
  | nil =>
    change omegaSectorCapacityLevel axis root q TreeN.zero U b ≤ 𝟘 + _
    rw [zero_add]
    exact le_refl _
  | cons x n ih =>
    cases x
    have h := le_trans ih (add_le_add_left _ (omegaSectorCapacity_level_step axis root q n hq U b))
    change omegaSectorCapacityLevel axis root q TreeN.zero U b ≤
      omegaEnergyOn axis U (appL (omegaSectorLevelEdges axis root q n) (omegaSectorEdgeCut axis root q n)) +
        omegaSectorCapacityLevel axis root q (TreeN.succ n) U b
    simpa only [omegaEnergyOn, sumL_appL, add_assoc, add_comm, add_left_comm] using h

theorem omegaSectorCapacity_cut (axis : TreeN) (root : OmegaNode axis)
    (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (U : OmegaNode axis → QStar) (b : QStar)
    (hz : ∀ w, InL w (omegaSectorWords q n) → U (omegaSelectedWordNode axis root w) = b) :
    (natCast q + -𝟙) * ((U root + -b) * (U root + -b)) ≤
      omegaEnergyOn axis U (omegaSectorEdgeCut axis root q n) := by
  have h := omegaSectorCapacity_cut_bound axis root q n hq U b
  have hzero : omegaSectorCapacityLevel axis root q n U b = 𝟘 := by
    unfold omegaSectorCapacityLevel
    rw [← omegaSectorWords_sum]
    apply sumL_eq_zero
    intro w hw
    rw [hz w hw, add_neg_cancel, mul_zero, mul_zero]
  rw [hzero, add_zero] at h
  exact h

theorem omegaSectorCapacity_global (axis : TreeN) (root : OmegaNode axis)
    (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (U : OmegaNode axis → QStar) (b M : QStar)
    (hz : ∀ w, InL w (omegaSectorWords q n) → U (omegaSelectedWordNode axis root w) = b)
    (hM : omegaEnergyBound axis U M) :
    (natCast q + -𝟙) * ((U root + -b) * (U root + -b)) ≤ M :=
  le_trans (omegaSectorCapacity_cut axis root q n hq U b hz)
    (hM _ (omegaSectorEdgeCut_nodup axis root q n))

end Rootless
end LocalStar
