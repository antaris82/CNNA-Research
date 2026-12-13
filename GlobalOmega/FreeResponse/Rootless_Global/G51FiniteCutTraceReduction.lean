import Rootless_Global.G50ComputedTerminalHull
import Rootless_Global.G12FiniteMin

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaFiniteCutTruncation (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum
    (U anchor + -omegaFiniteCutSum 𝟘 (omegaGradientCutCoordinates U F) anchor)
    (omegaGradientCutCoordinates U F)

theorem omegaFiniteCutTruncation_anchor
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCutTruncation anchor F U anchor = U anchor := by
  let C := omegaGradientCutCoordinates U F
  let S := sumL C (fun x =>
    omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 anchor)
  have hS : omegaFiniteCutSum 𝟘 C anchor = S := by
    change 𝟘 + S = S
    exact zero_add _
  change (U anchor + -omegaFiniteCutSum 𝟘 C anchor) + S = U anchor
  rw [hS, add_assoc, add_comm (-S) S, add_neg_cancel, add_zero]

theorem omegaFiniteCutTruncation_drop_inside
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor F U) e =
      omegaEdgeDrop TreeN.zero U e := by
  have hC : InL (e, -omegaEdgeDrop TreeN.zero U e)
      (omegaGradientCutCoordinates U F) := by
    exact inL_mapL (fun x => (x, -omegaEdgeDrop TreeN.zero U x)) he
  unfold omegaFiniteCutTruncation
  rw [omegaFiniteCutSum_drop_unique
    (U anchor + -omegaFiniteCutSum 𝟘 (omegaGradientCutCoordinates U F) anchor)
    (omegaGradientCutCoordinates U F)
    (omegaGradientCutCoordinates_nodup U F hF)
    e (-omegaEdgeDrop TreeN.zero U e) hC, neg_neg]

theorem omegaFiniteCutTruncation_drop_outside
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e F) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor F U) e = 𝟘 := by
  unfold omegaFiniteCutTruncation
  apply omegaFiniteCutSum_noExterior
  rw [omegaGradientCutCoordinates_edges]
  exact he

theorem omegaFiniteCutTruncation_energyOn
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation anchor F U) F =
      omegaEnergyOn TreeN.zero U F := by
  unfold omegaEnergyOn
  apply sumL_congr
  intro e he
  unfold omegaEdgeCost
  rw [omegaFiniteCutTruncation_drop_inside anchor F hF U e he]

theorem omegaFiniteCutTruncation_globalBound
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyBound TreeN.zero (omegaFiniteCutTruncation anchor F U)
      (omegaEnergyOn TreeN.zero U F) := by
  have h := omegaFiniteGradient_energyBound TreeN.zero
    (omegaFiniteCutTruncation anchor F U) F
    (omegaFiniteCutTruncation_drop_outside anchor F U)
  have hReindex :
      sumL (FTree.dedupL F)
        (omegaEdgeCost TreeN.zero (omegaFiniteCutTruncation anchor F U)) =
        omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation anchor F U) F := by
    change omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation anchor F U)
        (FTree.dedupL F) =
      omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation anchor F U) F
    exact omegaEnergyOn_perm TreeN.zero (omegaFiniteCutTruncation anchor F U)
      (FTree.dedupL F) F (FTree.nodup_dedupL F) hF
      (fun e => FTree.mem_dedupL F e)
  rw [hReindex, omegaFiniteCutTruncation_energyOn anchor F hF U] at h
  exact h

end Rootless
end LocalStar
