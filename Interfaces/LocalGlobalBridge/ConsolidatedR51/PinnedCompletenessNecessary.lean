import Rootless_Global.G743ScalarEnergyCompleteness
import Rootless_Global.G747UnrestrictedRealGradientIntegration

open CSR CRing TField TOField TreeR

namespace LocalStar.Rootless

def r51GlobalPinnedStrongComplete (p : OmegaNode TreeN.zero) : Prop :=
  ∀ (V : TreeN → OmegaPinnedRealEnergyCarrier p) (μ : TreeN → TreeN),
    OmegaPinnedRealEnergyCauchy V μ →
      ∃ L : OmegaPinnedRealEnergyCarrier p, OmegaPinnedRealStrongConverges V L

theorem r51_global_pinned_complete_requires_scalar
    (p : OmegaNode TreeN.zero) (h : r51GlobalPinnedStrongComplete p) :
    UnrestrictedCompleteness QStar := by
  apply (r201FiniteSupportComplete_iff_scalar p).mp
  intro V μ hc _
  exact h V μ hc

theorem r51_all_named_representable_requires_lpo
    (p : OmegaNode TreeN.zero)
    (h : ∀ U : OmegaPinnedRealEnergyCarrier p, r26HaarRepresentable p U) :
    TreeR.LPO :=
  r28AllHaarRepresentable_implies_lpo p h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r51_global_pinned_complete_requires_scalar
#print axioms LocalStar.Rootless.r51_all_named_representable_requires_lpo
