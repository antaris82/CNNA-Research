import Rootless_Global.G280CertifiedCutCompletion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- On rational potentials with explicit finite-cut certificates, the
    real tracked-limit embedding preserves every finite sampled primitive
    squared distance, even when the two certificates are unrelated. -/
theorem omegaCertifiedCutLimits_pair_energyOn
    (a : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U)
    (hV : omegaBoundedEnergy TreeN.zero V)
    (CU : OmegaCertifiedCut U)
    (CV : OmegaCertifiedCut V)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn
      (fun v => (omegaCertifiedCutLimit a U CU).potential v +
        -(omegaCertifiedCutLimit a V CV).potential v) F =
      TreeR.ofQ (omegaEnergyOn TreeN.zero (fun v => U v + -V v) F) := by
  rw [omegaCertifiedCutLimit_identified a U hU CU,
    omegaCertifiedCutLimit_identified a V hV CV]
  exact omegaPinnedRational_difference_energyOn a U V hU hV F

/-- The sampled distance of two certified energy states does not depend on
    the observer's anchor or on either explicit cut certificate. -/
theorem omegaCertifiedCutLimits_pair_anchor_invariant
    (a b : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U)
    (hV : omegaBoundedEnergy TreeN.zero V)
    (CU DU : OmegaCertifiedCut U)
    (CV DV : OmegaCertifiedCut V)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn
      (fun v => (omegaCertifiedCutLimit a U CU).potential v +
        -(omegaCertifiedCutLimit a V CV).potential v) F =
    omegaRealEnergyOn
      (fun v => (omegaCertifiedCutLimit b U DU).potential v +
        -(omegaCertifiedCutLimit b V DV).potential v) F := by
  rw [omegaCertifiedCutLimits_pair_energyOn a U V hU hV CU CV F,
    omegaCertifiedCutLimits_pair_energyOn b U V hU hV DU DV F]

end Rootless
end LocalStar
