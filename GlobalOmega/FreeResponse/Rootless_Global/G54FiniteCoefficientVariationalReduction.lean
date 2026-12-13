import Rootless_Global.G53PrimitiveFiniteHullVariationalEquivalence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaComputedHull_coefficientMinimum_lifts
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar)
    (htrace : ∀ v, InL v vs → U v = g v)
    (hminCut : ∀ (a : QStar)
      (C : List (OmegaOrientedEdge TreeN.zero × QStar)),
      mapL Prod.fst C = omegaComputedTerminalHullEdges anchor vs →
      (∀ v, InL v vs → omegaFiniteCutSum a C v = g v) →
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) ≤
        omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
          (omegaComputedTerminalHullEdges anchor vs)) :
    OmegaFiniteFreeResponse vs g
      (omegaFiniteCutTruncation anchor (omegaComputedTerminalHullEdges anchor vs) U)
      (omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs)) := by
  apply omegaComputedHull_finiteMinimum_lifts anchor vs g U htrace
  intro V hV
  let F := omegaComputedTerminalHullEdges anchor vs
  let C := omegaGradientCutCoordinates V F
  let a : QStar := V anchor + -omegaFiniteCutSum 𝟘 C anchor
  have hC : mapL Prod.fst C = F := omegaGradientCutCoordinates_edges V F
  have hCutTrace : ∀ v, InL v vs → omegaFiniteCutSum a C v = g v := by
    intro v hv
    change omegaFiniteCutTruncation anchor F V v = g v
    exact (omegaComputedTerminalHull_trace_preserved anchor vs V v hv).trans
      (hV v hv)
  have hmin := hminCut a C hC hCutTrace
  calc
    omegaEnergyOn TreeN.zero U F ≤
      omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C) F := hmin
    _ = omegaEnergyOn TreeN.zero V F := by
      change omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation anchor F V) F = _
      exact omegaFiniteCutTruncation_energyOn anchor F
        (omegaComputedTerminalHullEdges_nodup anchor vs) V

theorem omegaComputedHull_freeResponse_iff_finiteCoefficientMinimum
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar)
    (htrace : ∀ v, InL v vs → U v = g v) :
    (∀ (a : QStar) (C : List (OmegaOrientedEdge TreeN.zero × QStar)),
      mapL Prod.fst C = omegaComputedTerminalHullEdges anchor vs →
      (∀ v, InL v vs → omegaFiniteCutSum a C v = g v) →
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) ≤
        omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
          (omegaComputedTerminalHullEdges anchor vs)) ↔
    OmegaFiniteFreeResponse vs g
      (omegaFiniteCutTruncation anchor (omegaComputedTerminalHullEdges anchor vs) U)
      (omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs)) := by
  constructor
  · intro h
    exact omegaComputedHull_coefficientMinimum_lifts anchor vs g U htrace h
  · intro h a C hC htraceC
    have hComp : omegaEnergyBound TreeN.zero (omegaFiniteCutSum a C)
        (omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
          (omegaComputedTerminalHullEdges anchor vs)) := by
      have hOutside : ∀ e, ¬ InL e (omegaComputedTerminalHullEdges anchor vs) →
          omegaEdgeDrop TreeN.zero (omegaFiniteCutSum a C) e = 𝟘 := by
        intro e he
        apply omegaFiniteCutSum_noExterior
        rw [hC]
        exact he
      have hb := omegaFiniteGradient_energyBound TreeN.zero
        (omegaFiniteCutSum a C) (omegaComputedTerminalHullEdges anchor vs) hOutside
      have hReindex :
          sumL (FTree.dedupL (omegaComputedTerminalHullEdges anchor vs))
            (omegaEdgeCost TreeN.zero (omegaFiniteCutSum a C)) =
            omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
              (omegaComputedTerminalHullEdges anchor vs) := by
        change omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
            (FTree.dedupL (omegaComputedTerminalHullEdges anchor vs)) = _
        exact omegaEnergyOn_perm TreeN.zero (omegaFiniteCutSum a C)
          (FTree.dedupL (omegaComputedTerminalHullEdges anchor vs))
          (omegaComputedTerminalHullEdges anchor vs)
          (FTree.nodup_dedupL _) (omegaComputedTerminalHullEdges_nodup anchor vs)
          (fun e => FTree.mem_dedupL _ e)
      rw [hReindex] at hb
      exact hb
    exact h.2.2 (omegaFiniteCutSum a C)
      (omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
        (omegaComputedTerminalHullEdges anchor vs)) htraceC hComp

end Rootless
end LocalStar
