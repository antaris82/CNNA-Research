import Rootless_Global.G51FiniteCutTraceReduction
import Rootless_Global.G31ConfluentOrderedPath

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaComputedTerminalHull_trace_preserved
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar)
    (v : OmegaNode TreeN.zero) (hv : InL v vs) :
    omegaFiniteCutTruncation anchor (omegaComputedTerminalHullEdges anchor vs) U v =
      U v := by
  let F := omegaComputedTerminalHullEdges anchor vs
  let W := omegaFiniteCutTruncation anchor F U
  let p := omegaComputedConfluentPath anchor v
  have hF : NodupL F := omegaComputedTerminalHullEdges_nodup anchor vs
  have hpath : ∀ e, InL e (appL (omegaUpEdges anchor p.leftLength)
      (omegaUpEdges v p.rightLength)) → InL e F := by
    intro e he
    apply (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mpr
    exact ⟨v, hv, (omegaComputedPairHullEdges_mem_iff anchor v e).mp he⟩
  have hdrop : ∀ e,
      InL e (appL (omegaUpEdges anchor p.leftLength)
        (omegaUpEdges v p.rightLength)) →
      omegaEdgeDrop TreeN.zero U e = omegaEdgeDrop TreeN.zero W e := by
    intro e he
    exact (omegaFiniteCutTruncation_drop_inside anchor F hF U e (hpath e he)).symm
  have hl :
      sumL (omegaUpEdges anchor p.leftLength) (omegaEdgeDrop TreeN.zero U) =
      sumL (omegaUpEdges anchor p.leftLength) (omegaEdgeDrop TreeN.zero W) := by
    apply sumL_congr
    intro e he
    exact hdrop e (inL_appL_left _ he)
  have hr :
      sumL (omegaUpEdges v p.rightLength) (omegaEdgeDrop TreeN.zero U) =
      sumL (omegaUpEdges v p.rightLength) (omegaEdgeDrop TreeN.zero W) := by
    apply sumL_congr
    intro e he
    exact hdrop e (inL_appL_right _ he)
  have heq : U anchor + -U v = W anchor + -W v := by
    calc
      U anchor + -U v =
          sumL (omegaUpEdges v p.rightLength) (omegaEdgeDrop TreeN.zero U) +
            -sumL (omegaUpEdges anchor p.leftLength) (omegaEdgeDrop TreeN.zero U) :=
        (omegaConfluentPath_drop_identity anchor v p U).symm
      _ = sumL (omegaUpEdges v p.rightLength) (omegaEdgeDrop TreeN.zero W) +
            -sumL (omegaUpEdges anchor p.leftLength) (omegaEdgeDrop TreeN.zero W) := by
        rw [hr, hl]
      _ = W anchor + -W v := omegaConfluentPath_drop_identity anchor v p W
  have hAnchor : W anchor = U anchor := omegaFiniteCutTruncation_anchor anchor F U
  rw [hAnchor] at heq
  have hn : -U v = -W v := CRing.add_left_cancel heq
  have hn' := congrArg (fun x : QStar => -x) hn
  rw [neg_neg, neg_neg] at hn'
  exact hn'.symm

theorem omegaComputedTerminalHull_finiteReduction
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    let F := omegaComputedTerminalHullEdges anchor vs
    let W := omegaFiniteCutTruncation anchor F U
    (∀ v, InL v vs → W v = U v) ∧
      omegaEnergyBound TreeN.zero W (omegaEnergyOn TreeN.zero U F) ∧
      (∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero W e = 𝟘) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact omegaComputedTerminalHull_trace_preserved anchor vs U v hv
  · exact omegaFiniteCutTruncation_globalBound anchor _
      (omegaComputedTerminalHullEdges_nodup anchor vs) U
  · intro e he
    exact omegaFiniteCutTruncation_drop_outside anchor _ U e he

end Rootless
end LocalStar
