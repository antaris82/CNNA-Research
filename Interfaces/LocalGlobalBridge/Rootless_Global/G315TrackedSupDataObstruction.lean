import Rootless_Global.G312FirstHitSupremum
import Rootless_Global.G314TrackedRepresentativeKernel

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaConstantRationalTracked (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) : OmegaTrackedRationalEnergyData where
  potential := fun _ => U
  modulus := fun _ => TreeN.zero
  cauchy := by
    intro k n m hn hm F hF
    have hf : (fun v => U v + -U v) = (fun _ => (𝟘 : QStar)) := by
      funext v
      exact add_neg_cancel (U v)
    change omegaEnergyOn TreeN.zero (fun v => U v + -U v) F ≤ eps (K := QStar) k
    rw [hf, omegaEnergyOn_const]
    exact eps_nonneg (K := QStar) k
  bounded := fun _ => hU

theorem omegaConstantRationalTracked_limit (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) (a : OmegaNode TreeN.zero) :
    omegaTrackedRationalLimit (omegaConstantRationalTracked U hU) a =
      omegaPinnedRationalPotential a U hU := by
  apply omegaPinnedReal_ext
  intro v
  have h := omegaGeneralLimitPotential_converges
    (omegaConstantRationalTracked U hU).potential
    (omegaConstantRationalTracked U hU).modulus
    (omegaConstantRationalTracked U hU).cauchy a v
  change TreeR.ConvergesTo (fun _ => TreeR.ofQ (U v + -U a))
    ((omegaTrackedRationalLimit (omegaConstantRationalTracked U hU) a).potential v) at h
  have hc := omegaRealConverges_constant (TreeR.ofQ (U v + -U a))
  have he := TreeR.limit_unique h hc
  change (omegaTrackedRationalLimit (omegaConstantRationalTracked U hU) a).potential v =
    TreeR.ofQ (U v) + -TreeR.ofQ (U a)
  rw [← TreeR.ofQ_neg, ← TreeR.ofQ_add]
  exact he

theorem omegaAllTrackedLimitSupData_implies_LPO
    (a : OmegaNode TreeN.zero)
    (H : ∀ T : OmegaTrackedRationalEnergyData,
      Nonempty (TreeR.SupData (OmegaRealSampleEnergySet
        (omegaTrackedRationalLimit T a).potential))) : TreeR.LPO := by
  intro p
  let U := omegaFirstHitData p
  have hU : omegaBoundedEnergy TreeN.zero U := ⟨𝟙, omegaFirstHitData_energyBound p⟩
  obtain ⟨D⟩ := H (omegaConstantRationalTracked U hU)
  rw [omegaConstantRationalTracked_limit] at D
  exact omegaFirstHit_pinnedSupData_decides p a D

end Rootless
end LocalStar
