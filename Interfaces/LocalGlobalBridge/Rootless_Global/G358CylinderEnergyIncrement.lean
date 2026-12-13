import Rootless_Global.G296BalancedShellCurrent
import Rootless_Global.G266PrimitiveSectorLevels

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaCylinderIncrement (axis : TreeN) (root : OmegaNode axis) {b : TreeN}
    (U : OmegaNode axis → QStar) : Word (Child b) → QStar
  | [] => 𝟘
  | c :: w => U (omegaSelectedWordNode axis root w) +
      -U (omegaSelectedWordNode axis root (c :: w))

def omegaCylinderNormalizedIncrementEnergy (axis : TreeN) (root : OmegaNode axis)
    (b n : TreeN) (U : OmegaNode axis → QStar) : QStar :=
  inv (omegaWordLevelCount b (TreeN.succ n)) *
    omegaWordLevelSum b (TreeN.succ n)
      (fun w => omegaCylinderIncrement axis root U w * omegaCylinderIncrement axis root U w)

theorem omegaCylinderIncrement_shellEnergy (axis : TreeN) (root : OmegaNode axis)
    (b n : TreeN) (U : OmegaNode axis → QStar) :
    omegaWordLevelSum b (TreeN.succ n)
      (fun w => omegaCylinderIncrement axis root U w * omegaCylinderIncrement axis root U w) =
    omegaEnergyOn axis U (omegaSectorLevelEdges axis root b n) := by
  rw [omegaWordLevelSum_succ_front]
  unfold omegaEnergyOn omegaSectorLevelEdges
  rw [sumL_bindL, ← omegaSectorWords_sum]
  apply sumL_congr
  intro w _
  rw [sectorSumMap, FinSum.sumC_eq_fold, ← sumL_eq_sumList]
  rfl

theorem omegaCylinderNormalizedIncrementEnergy_exact
    (axis : TreeN) (root : OmegaNode axis) (b n : TreeN)
    (U : OmegaNode axis → QStar) :
    omegaCylinderNormalizedIncrementEnergy axis root b n U =
      inv (omegaWordLevelCount b (TreeN.succ n)) *
        omegaEnergyOn axis U (omegaSectorLevelEdges axis root b n) := by
  unfold omegaCylinderNormalizedIncrementEnergy
  rw [omegaCylinderIncrement_shellEnergy]

theorem omegaCylinderLevelCount_pos (b n : TreeN)
    (hb : (𝟘 : QStar) < natCast b) :
    (𝟘 : QStar) < omegaWordLevelCount b n := by
  induction n with
  | nil => exact zero_lt_one
  | cons x n ih =>
    cases x
    change (𝟘 : QStar) < natCast b * omegaWordLevelCount b n
    exact mul_pos hb ih

theorem omegaCylinderNormalizedIncrementEnergy_bound
    (axis : TreeN) (root : OmegaNode axis) (b n : TreeN)
    (U : OmegaNode axis → QStar) (M : QStar)
    (hb : (𝟘 : QStar) < natCast b) (hM : omegaEnergyBound axis U M) :
    omegaCylinderNormalizedIncrementEnergy axis root b n U ≤
      inv (omegaWordLevelCount b (TreeN.succ n)) * M := by
  rw [omegaCylinderNormalizedIncrementEnergy_exact]
  exact mul_le_mul_of_nonneg_left
    (le_of_lt (inv_pos (omegaCylinderLevelCount_pos b (TreeN.succ n) hb)))
    (hM _ (omegaSectorLevelEdges_nodup axis root b n))

theorem omegaBinaryCylinderLevelCount (n : TreeN) :
    omegaWordLevelCount (TreeN.succ TreeN.one) n = natCast (K := QStar) (twoPow n) := by
  induction n with
  | nil =>
    change (𝟙 : QStar) = natCast TreeN.one
    rw [natCast_one]
  | cons x n ih =>
    cases x
    change natCast (TreeN.succ TreeN.one) *
      omegaWordLevelCount (TreeN.succ TreeN.one) n =
        natCast (twoPow n + twoPow n)
    have ht : natCast (K := QStar) (TreeN.succ TreeN.one) = 𝟙 + 𝟙 := by
      change natCast (K := QStar) (TreeN.one + TreeN.one) = _
      rw [natCast_add, natCast_one]
    rw [ih, ht, natCast_add, right_distrib, one_mul]

theorem omegaBinaryCylinderIncrementEnergy_bound
    (axis : TreeN) (root : OmegaNode axis) (n : TreeN)
    (U : OmegaNode axis → QStar) (M : QStar) (hM : omegaEnergyBound axis U M) :
    omegaCylinderNormalizedIncrementEnergy axis root (TreeN.succ TreeN.one) n U ≤
      eps (K := QStar) (TreeN.succ n) * M := by
  have hb : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one) :=
    natCast_pos (TreeN.zero_lt_succ _)
  have h := omegaCylinderNormalizedIncrementEnergy_bound axis root
    (TreeN.succ TreeN.one) n U M hb hM
  rw [omegaBinaryCylinderLevelCount] at h
  exact h

end Rootless
end LocalStar
