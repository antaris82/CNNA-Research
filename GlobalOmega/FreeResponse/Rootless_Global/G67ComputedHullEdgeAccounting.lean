import Rootless_Global.G54FiniteCoefficientVariationalReduction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaComputedHullCoordinates (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    List (OmegaOrientedEdge TreeN.zero × QStar) :=
  omegaGradientCutCoordinates U (omegaComputedTerminalHullEdges anchor vs)

def omegaComputedHullBaseline (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) : QStar :=
  U anchor + -omegaFiniteCutSum 𝟘 (omegaComputedHullCoordinates anchor vs U) anchor

def omegaComputedHullCutRealization (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum (omegaComputedHullBaseline anchor vs U)
    (omegaComputedHullCoordinates anchor vs U)

theorem omegaComputedHull_pairwisePathSupport
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      ∃ v, InL v vs ∧ InL e (omegaComputedPairHullEdges anchor v) := by
  constructor
  · intro he
    obtain ⟨v, hv, hsep⟩ :=
      (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mp he
    exact ⟨v, hv, (omegaComputedPairHullEdges_mem_iff anchor v e).mpr hsep⟩
  · intro h
    obtain ⟨v, hv, he⟩ := h
    exact (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mpr
      ⟨v, hv, (omegaComputedPairHullEdges_mem_iff anchor v e).mp he⟩

theorem omegaComputedHullCoordinates_edges
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    mapL Prod.fst (omegaComputedHullCoordinates anchor vs U) =
      omegaComputedTerminalHullEdges anchor vs := by
  exact omegaGradientCutCoordinates_edges U _

theorem omegaComputedHullCoordinates_nodup
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    NodupL (mapL Prod.fst (omegaComputedHullCoordinates anchor vs U)) := by
  rw [omegaComputedHullCoordinates_edges]
  exact omegaComputedTerminalHullEdges_nodup anchor vs

theorem omegaComputedHullCutRealization_eq_truncation
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaComputedHullCutRealization anchor vs U =
      omegaFiniteCutTruncation anchor (omegaComputedTerminalHullEdges anchor vs) U := by
  rfl

theorem omegaComputedHullCutRealization_trace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar)
    (v : OmegaNode TreeN.zero) (hv : InL v vs) :
    omegaComputedHullCutRealization anchor vs U v = U v := by
  rw [omegaComputedHullCutRealization_eq_truncation]
  exact omegaComputedTerminalHull_trace_preserved anchor vs U v hv

theorem omegaComputedHullCutRealization_exterior
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (omegaComputedTerminalHullEdges anchor vs)) :
    omegaEdgeDrop TreeN.zero (omegaComputedHullCutRealization anchor vs U) e = 𝟘 := by
  rw [omegaComputedHullCutRealization_eq_truncation]
  exact omegaFiniteCutTruncation_drop_outside anchor _ U e he

theorem omegaComputedHullCutRealization_energySquares
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero (omegaComputedHullCutRealization anchor vs U)
      (omegaComputedTerminalHullEdges anchor vs) =
        sumL (omegaComputedHullCoordinates anchor vs U)
          (fun p => p.2 * p.2) := by
  let F := omegaComputedTerminalHullEdges anchor vs
  let C := omegaComputedHullCoordinates anchor vs U
  let a := omegaComputedHullBaseline anchor vs U
  have hC : mapL Prod.fst C = F :=
    omegaComputedHullCoordinates_edges anchor vs U
  have hd : NodupL (mapL Prod.fst C) :=
    omegaComputedHullCoordinates_nodup anchor vs U
  change omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C) F =
    sumL C (fun p => p.2 * p.2)
  calc
    omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C) F =
        omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C) (mapL Prod.fst C) := by
          rw [hC]
    _ = sumL C (fun p => p.2 * p.2) :=
      omegaFiniteCutSum_energyOn_exact a C hd

theorem omegaComputedHull_energySquares
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) =
      sumL (omegaComputedHullCoordinates anchor vs U)
        (fun p => p.2 * p.2) := by
  calc
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) =
        omegaEnergyOn TreeN.zero
          (omegaFiniteCutTruncation anchor
            (omegaComputedTerminalHullEdges anchor vs) U)
          (omegaComputedTerminalHullEdges anchor vs) :=
      (omegaFiniteCutTruncation_energyOn anchor _
        (omegaComputedTerminalHullEdges_nodup anchor vs) U).symm
    _ = omegaEnergyOn TreeN.zero (omegaComputedHullCutRealization anchor vs U)
          (omegaComputedTerminalHullEdges anchor vs) := by
      rw [omegaComputedHullCutRealization_eq_truncation]
    _ = sumL (omegaComputedHullCoordinates anchor vs U)
          (fun p => p.2 * p.2) :=
      omegaComputedHullCutRealization_energySquares anchor vs U

theorem omegaComputedHullCutRealization_globalBoundSquares
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyBound TreeN.zero (omegaComputedHullCutRealization anchor vs U)
      (sumL (omegaComputedHullCoordinates anchor vs U)
        (fun p => p.2 * p.2)) := by
  have hb := omegaFiniteCutTruncation_globalBound anchor
    (omegaComputedTerminalHullEdges anchor vs)
    (omegaComputedTerminalHullEdges_nodup anchor vs) U
  rw [← omegaComputedHullCutRealization_eq_truncation anchor vs U] at hb
  rw [omegaComputedHull_energySquares anchor vs U] at hb
  exact hb

end Rootless
end LocalStar
