import ConsolidatedR67.HaarCompletenessSandwich
import Rootless_Global.G282OneEdgeRealEmbedding
import Rootless_Global.G324FiniteRealEdgeIntegration
import Rootless_Global.G0j44GaugeTransport
import Rootless_Global.G0j45EdgewiseLimitUniqueness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

def r71G282Unit (p : OmegaNode TreeN.zero) : OmegaPinnedRealEnergyCarrier p :=
  omegaPinnedRealRebase
    (omegaOneEdgeReal (OmegaNode.spine TreeZ.zeroZ) TreeN.zero (-TreeR.ofQ 𝟙)) p

theorem r71G282Unit_edgeDrop (p : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (r71G282Unit p).potential e = r67C_g e := by
  unfold r71G282Unit
  rw [omegaPinnedRealRebase_edgeDrop]
  by_cases he : e = r67C_edge
  · subst e
    change omegaRealEdgeDrop
        (omegaOneEdgeReal (OmegaNode.spine TreeZ.zeroZ) TreeN.zero (-TreeR.ofQ 𝟙)).potential
        (OmegaNode.spine TreeZ.zeroZ, TreeN.zero) = TreeR.ofQ (pt r67C_edge r67C_edge)
    rw [omegaOneEdgeReal_drop, neg_neg, pt_self]
  · have hne : e ≠ (OmegaNode.spine TreeZ.zeroZ, TreeN.zero) := he
    rw [omegaOneEdgeReal_drop_outside _ _ _ e hne]
    change (𝟘 : TreeR QStar) = TreeR.ofQ (pt r67C_edge e)
    rw [pt_ne he, TreeR.ofQ_zero]

theorem r71G282Unit_eq_r67C_U0 (p : OmegaNode TreeN.zero) :
    r71G282Unit p = r67C_U0 p := by
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  exact (r71G282Unit_edgeDrop p e).trans (r67C_U0_drop p e).symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r71G282Unit_edgeDrop
#print axioms LocalStar.Rootless.r71G282Unit_eq_r67C_U0
