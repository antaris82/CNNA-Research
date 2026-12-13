import Rootless_Global.G282OneEdgeRealEmbedding
import Rootless_Global.G283ConstructiveSqrtFive

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! # G284 — A real energy element that is not rational

The pinned real energy carrier is strictly larger than the pinned image of
the rational potentials of bounded energy: the one-edge element with
coefficient `√5` is in the carrier and is not such an image.

Scope.  The witness lives on a single primitive edge; its irrationality
comes from the scalar completion `TreeR QStar`, not from the infinite
geometry of Omega. -/

/-- The one-edge element with coefficient `√5`. -/
def omegaSqrtFiveEdge (v : OmegaNode TreeN.zero) (c : TreeN) :
    OmegaPinnedRealEnergyCarrier v :=
  omegaOneEdgeReal v c omegaSqrtFiveReal

/-- Its primitive edge cost on `(v, c)` is exactly five. -/
theorem omegaSqrtFiveEdge_cost (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaRealEdgeCost (omegaSqrtFiveEdge v c).potential (v, c) =
      TreeR.ofQ FiveSq.fiveQ := by
  unfold omegaRealEdgeCost omegaSqrtFiveEdge
  rw [omegaOneEdgeReal_drop, neg_mul_neg]
  exact omegaSqrtFiveReal_square

/-- **Strict extension.**  No rational potential of bounded energy has the
    `√5` edge element as its pinned real image. -/
theorem omegaSqrtFiveEdge_not_rational (v : OmegaNode TreeN.zero) (c : TreeN)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) :
    omegaPinnedRationalPotential v U hU ≠ omegaSqrtFiveEdge v c :=
  omegaOneEdgeReal_not_rational v c omegaSqrtFiveReal
    omegaSqrtFiveReal_irrational U hU

/-- In particular it is not a certified cut limit of any rational
    potential (G280). -/
theorem omegaSqrtFiveEdge_not_certifiedLimit (v : OmegaNode TreeN.zero)
    (c : TreeN) (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) (C : OmegaCertifiedCut U) :
    omegaCertifiedCutLimit v U C ≠ omegaSqrtFiveEdge v c := by
  rw [omegaCertifiedCutLimit_identified v U hU C]
  exact omegaSqrtFiveEdge_not_rational v c U hU

end Rootless
end LocalStar
