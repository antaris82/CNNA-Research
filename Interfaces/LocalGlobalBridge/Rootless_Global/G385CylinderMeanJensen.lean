import Rootless_Global.G370SectorCylinderCauchy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSectorCylinderMean (q n : TreeN) (f : Word (Child q) → QStar) : QStar :=
  omegaSectorCylinderWeight q n * omegaWordLevelSum q n f

theorem omegaSectorCylinderMean_square_le (q n : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (f : Word (Child q) → QStar) :
    omegaSectorCylinderMean q n f * omegaSectorCylinderMean q n f ≤
      omegaSectorCylinderMean q n (fun w => f w * f w) := by
  let weight := omegaSectorCylinderWeight q n
  have h := omegaWeightedCauchy (omegaSectorWords q n) (fun _ => weight) f
    (fun _ _ => omegaSectorCylinderWeight_nonneg q hq n)
  rw [sumL_mul_left, sumL_mul_left] at h
  have hs : sumL (omegaSectorWords q n) (fun _ => weight) = 𝟙 := by
    rw [omegaSectorWords_sum, omegaWordLevelSum_const]
    change omegaWordLevelCount q n * inv (omegaWordLevelCount q n) = 𝟙
    exact mul_inv_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq))
  rw [hs, one_mul, omegaSectorWords_sum, omegaSectorWords_sum] at h
  exact h

theorem omegaCylinderOldWord_depth {α : Type} (w : Word α) :
    omegaCylinderOldWord (Word.depth w) w = [] := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

theorem omegaSectorCylinderMean_sub (q n : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (a : QStar) (f : Word (Child q) → QStar) :
    omegaSectorCylinderMean q n (fun w => a + -f w) =
      a + -omegaSectorCylinderMean q n f := by
  unfold omegaSectorCylinderMean
  rw [omegaCylinderLevelSum_add, omegaWordLevelSum_const]
  have hneg : omegaWordLevelSum q n (fun w => -f w) = -omegaWordLevelSum q n f := by
    rw [← omegaSectorWords_sum, sumL_neg, omegaSectorWords_sum]
  rw [hneg, left_distrib, ← mul_assoc]
  change inv (omegaWordLevelCount q n) * omegaWordLevelCount q n * a +
    omegaSectorCylinderWeight q n * -omegaWordLevelSum q n f = _
  rw [inv_mul_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq)), one_mul, mul_neg]

theorem omegaSectorCylinder_rootMean_square_le (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (k : TreeN) :
    (U root + -omegaSectorCylinderMean q k (fun w => U (omegaSelectedWordNode axis root w))) *
      (U root + -omegaSectorCylinderMean q k (fun w => U (omegaSelectedWordNode axis root w))) ≤
    omegaSectorCylinderMean q k (fun w =>
      (U root + -U (omegaSelectedWordNode axis root w)) *
        (U root + -U (omegaSelectedWordNode axis root w))) := by
  have h := omegaSectorCylinderMean_square_le q k hq
    (fun w => U root + -U (omegaSelectedWordNode axis root w))
  rw [omegaSectorCylinderMean_sub q k hq] at h
  exact h

theorem omegaSectorCylinder_rootDifferenceEnergy (q : TreeN) (axis : TreeN)
    (root : OmegaNode axis) (U : OmegaNode axis → QStar) (k : TreeN) :
    omegaSectorCylinderTraceDifferenceEnergy q axis root U TreeN.zero k =
      omegaSectorCylinderMean q k (fun w =>
        (U root + -U (omegaSelectedWordNode axis root w)) *
        (U root + -U (omegaSelectedWordNode axis root w))) := by
  unfold omegaSectorCylinderTraceDifferenceEnergy omegaSectorCylinderMean
  rw [TreeN.add_zero]
  apply congrArg (fun x : QStar => omegaSectorCylinderWeight q k * x)
  rw [← omegaSectorWords_sum, ← omegaSectorWords_sum]
  apply sumL_congr
  intro w hw
  have hd := omegaSectorWords_depth q k w hw
  unfold omegaSectorWindowDifference
  rw [← hd, omegaCylinderOldWord_depth]
  rfl

theorem omegaSectorCylinder_rootDifference_local (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (k : TreeN) :
    omegaSectorCylinderMean q k (fun w =>
        (U root + -U (omegaSelectedWordNode axis root w)) *
        (U root + -U (omegaSelectedWordNode axis root w))) ≤
      omegaSectorWindowWeight q TreeN.zero k *
        omegaEnergyOn axis U (omegaSectorWindowEdges q axis root TreeN.zero k) := by
  rw [← omegaSectorCylinder_rootDifferenceEnergy]
  exact omegaSectorCylinderTraceDifference_window_bound q hq axis root U TreeN.zero k

theorem omegaSectorCylinder_rootDifference_bound (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (M : QStar) (hM : omegaEnergyBound axis U M)
    (k : TreeN) :
    omegaSectorCylinderMean q k (fun w =>
        (U root + -U (omegaSelectedWordNode axis root w)) *
        (U root + -U (omegaSelectedWordNode axis root w))) ≤
      omegaSectorWindowWeight q TreeN.zero k * M := by
  rw [← omegaSectorCylinder_rootDifferenceEnergy]
  exact omegaSectorCylinderTraceDifference_energy_bound q hq axis root U M hM TreeN.zero k

theorem omegaSectorCylinder_rootMean_local_bound (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (k : TreeN) :
    (U root + -omegaSectorCylinderMean q k (fun w => U (omegaSelectedWordNode axis root w))) *
      (U root + -omegaSectorCylinderMean q k (fun w => U (omegaSelectedWordNode axis root w))) ≤
      omegaSectorWindowWeight q TreeN.zero k *
        omegaEnergyOn axis U (omegaSectorWindowEdges q axis root TreeN.zero k) :=
  le_trans (omegaSectorCylinder_rootMean_square_le q hq axis root U k)
    (omegaSectorCylinder_rootDifference_local q hq axis root U k)

theorem omegaSectorCylinder_rootMean_local_budget (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (k : TreeN) (M : QStar)
    (hM : omegaEnergyOn axis U (omegaSectorWindowEdges q axis root TreeN.zero k) ≤ M) :
    (U root + -omegaSectorCylinderMean q k (fun w => U (omegaSelectedWordNode axis root w))) *
      (U root + -omegaSectorCylinderMean q k (fun w => U (omegaSelectedWordNode axis root w))) ≤
      omegaSectorWindowWeight q TreeN.zero k * M :=
  le_trans (omegaSectorCylinder_rootMean_local_bound q hq axis root U k)
    (mul_le_mul_of_nonneg_left (omegaSectorWindowWeight_nonneg q hq TreeN.zero k) hM)

theorem omegaSectorCylinder_rootMean_global_bound (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) < natCast q + -𝟙)
    (axis : TreeN) (root : OmegaNode axis) (U : OmegaNode axis → QStar)
    (M : QStar) (hM : omegaEnergyBound axis U M) (k : TreeN) :
    (U root + -omegaSectorCylinderMean q k (fun w => U (omegaSelectedWordNode axis root w))) *
      (U root + -omegaSectorCylinderMean q k (fun w => U (omegaSelectedWordNode axis root w))) ≤
      inv (natCast q + -𝟙) * M := by
  have h := omegaSectorCylinderTraceDifference_geometric_bound q hq hp axis root U M hM
    (omegaEnergyBound_nonneg axis U M hM) TreeN.zero k
  rw [omegaSectorCylinder_rootDifferenceEnergy] at h
  have hw : omegaSectorCylinderWeight q TreeN.zero = 𝟙 := by
    change inv (𝟙 : QStar) = 𝟙
    exact inv_one
  rw [hw, one_mul] at h
  exact le_trans (omegaSectorCylinder_rootMean_square_le q hq axis root U k) h

end Rootless
end LocalStar
