import Rootless_Global.G358CylinderEnergyIncrement

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaBinaryCylinderEnergyWindow (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) : TreeN → TreeN → QStar
  | _, [] => 𝟘
  | n, _ :: k => omegaCylinderNormalizedIncrementEnergy axis root
      (TreeN.succ TreeN.one) n U + omegaBinaryCylinderEnergyWindow axis root U (TreeN.succ n) k

theorem omegaBinaryCylinderEnergyWindow_bound (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (M : QStar) (hM : omegaEnergyBound axis U M)
    (n k : TreeN) :
    omegaBinaryCylinderEnergyWindow axis root U n k ≤ eps (K := QStar) n * M := by
  induction k generalizing n with
  | nil =>
    change (𝟘 : QStar) ≤ eps (K := QStar) n * M
    exact mul_nonneg (eps_nonneg (K := QStar) n) (omegaEnergyBound_nonneg axis U M hM)
  | cons x k ih =>
    cases x
    change omegaCylinderNormalizedIncrementEnergy axis root (TreeN.succ TreeN.one) n U +
      omegaBinaryCylinderEnergyWindow axis root U (TreeN.succ n) k ≤ _
    have h := add_le_add (omegaBinaryCylinderIncrementEnergy_bound axis root n U M hM)
      (ih (TreeN.succ n))
    rw [← right_distrib, eps_succ_add] at h
    exact h

end Rootless
end LocalStar
