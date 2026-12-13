import Rootless_Global.G52ComputedTerminalTraceInterpolation
import Rootless_Global.G23FiniteSaturationRigidity
import Rootless_Global.G19AnchoredCutReconstruction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFreeResponse_computedHull_lower
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    E ≤ omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) := by
  let F := omegaComputedTerminalHullEdges anchor vs
  let W := omegaFiniteCutTruncation anchor F U
  have htrace : ∀ v, InL v vs → W v = g v := by
    intro v hv
    exact (omegaComputedTerminalHull_trace_preserved anchor vs U v hv).trans
      (hU.1 v hv)
  exact hU.2.2 W (omegaEnergyOn TreeN.zero U F) htrace
    (omegaFiniteCutTruncation_globalBound anchor F
      (omegaComputedTerminalHullEdges_nodup anchor vs) U)

theorem omegaFreeResponse_computedHull_saturates
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) = E := by
  exact TOField.le_antisymm
    (hU.2.1 _ (omegaComputedTerminalHullEdges_nodup anchor vs))
    (omegaFreeResponse_computedHull_lower anchor vs g U E hU)

theorem omegaFreeResponse_computedHull_exterior_zero
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (omegaComputedTerminalHullEdges anchor vs)) :
    omegaEdgeDrop TreeN.zero U e = 𝟘 := by
  exact omegaEnergyBound_saturated_exterior_zero TreeN.zero U E
    (omegaComputedTerminalHullEdges anchor vs)
    (omegaComputedTerminalHullEdges_nodup anchor vs) hU.2.1
    (omegaFreeResponse_computedHull_saturates anchor vs g U E hU) e he

theorem omegaFreeResponse_computedHull_reconstruct
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    U = omegaFiniteCutTruncation anchor
      (omegaComputedTerminalHullEdges anchor vs) U := by
  unfold omegaFiniteCutTruncation
  exact omegaGradientCutCoordinates_reconstruct_at U
    (omegaComputedTerminalHullEdges anchor vs)
    (omegaComputedTerminalHullEdges_nodup anchor vs)
    (fun e he => omegaFreeResponse_computedHull_exterior_zero
      anchor vs g U E hU e he) anchor

theorem omegaComputedHull_finiteMinimum_lifts
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar)
    (htrace : ∀ v, InL v vs → U v = g v)
    (hmin : ∀ V : OmegaNode TreeN.zero → QStar,
      (∀ v, InL v vs → V v = g v) →
        omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) ≤
          omegaEnergyOn TreeN.zero V (omegaComputedTerminalHullEdges anchor vs)) :
    OmegaFiniteFreeResponse vs g
      (omegaFiniteCutTruncation anchor (omegaComputedTerminalHullEdges anchor vs) U)
      (omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs)) := by
  let F := omegaComputedTerminalHullEdges anchor vs
  let W := omegaFiniteCutTruncation anchor F U
  constructor
  · intro v hv
    exact (omegaComputedTerminalHull_trace_preserved anchor vs U v hv).trans
      (htrace v hv)
  · constructor
    · exact omegaFiniteCutTruncation_globalBound anchor F
        (omegaComputedTerminalHullEdges_nodup anchor vs) U
    · intro V M hV hM
      exact TOField.le_trans (hmin V hV)
        (hM F (omegaComputedTerminalHullEdges_nodup anchor vs))

end Rootless
end LocalStar
