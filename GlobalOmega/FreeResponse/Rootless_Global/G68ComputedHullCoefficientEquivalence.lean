import Rootless_Global.G67ComputedHullEdgeAccounting

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaComputedHull_coefficientCompetitorEnergy
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (a : QStar) (C : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hC : mapL Prod.fst C = omegaComputedTerminalHullEdges anchor vs) :
    omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
      (omegaComputedTerminalHullEdges anchor vs) =
        sumL C (fun p => p.2 * p.2) := by
  have hd : NodupL (mapL Prod.fst C) := by
    rw [hC]
    exact omegaComputedTerminalHullEdges_nodup anchor vs
  calc
    omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
        (omegaComputedTerminalHullEdges anchor vs) =
      omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
        (mapL Prod.fst C) := by rw [hC]
    _ = sumL C (fun p => p.2 * p.2) :=
      omegaFiniteCutSum_energyOn_exact a C hd

theorem omegaComputedHull_coefficientWitness
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    ∃ (a : QStar) (C : List (OmegaOrientedEdge TreeN.zero × QStar)),
      mapL Prod.fst C = omegaComputedTerminalHullEdges anchor vs ∧
      (∀ v, InL v vs → omegaFiniteCutSum a C v = U v) ∧
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) =
        sumL C (fun p => p.2 * p.2) := by
  refine ⟨omegaComputedHullBaseline anchor vs U,
    omegaComputedHullCoordinates anchor vs U, ?_, ?_, ?_⟩
  · exact omegaComputedHullCoordinates_edges anchor vs U
  · intro v hv
    exact omegaComputedHullCutRealization_trace anchor vs U v hv
  · exact omegaComputedHull_energySquares anchor vs U

theorem omegaComputedHull_freeResponse_iff_squaredCoefficientMinimum
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar)
    (htrace : ∀ v, InL v vs → U v = g v) :
    (∀ (a : QStar) (C : List (OmegaOrientedEdge TreeN.zero × QStar)),
      mapL Prod.fst C = omegaComputedTerminalHullEdges anchor vs →
      (∀ v, InL v vs → omegaFiniteCutSum a C v = g v) →
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) ≤
        sumL C (fun p => p.2 * p.2)) ↔
    OmegaFiniteFreeResponse vs g
      (omegaFiniteCutTruncation anchor (omegaComputedTerminalHullEdges anchor vs) U)
      (omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs)) := by
  constructor
  · intro hmin
    apply (omegaComputedHull_freeResponse_iff_finiteCoefficientMinimum
      anchor vs g U htrace).mp
    intro a C hC hCtrace
    calc
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) ≤
          sumL C (fun p => p.2 * p.2) := hmin a C hC hCtrace
      _ = omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
          (omegaComputedTerminalHullEdges anchor vs) :=
        (omegaComputedHull_coefficientCompetitorEnergy anchor vs a C hC).symm
  · intro hresponse
    have hmin := (omegaComputedHull_freeResponse_iff_finiteCoefficientMinimum
      anchor vs g U htrace).mpr hresponse
    intro a C hC hCtrace
    calc
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) ≤
          omegaEnergyOn TreeN.zero (omegaFiniteCutSum a C)
            (omegaComputedTerminalHullEdges anchor vs) :=
        hmin a C hC hCtrace
      _ = sumL C (fun p => p.2 * p.2) :=
        omegaComputedHull_coefficientCompetitorEnergy anchor vs a C hC

end Rootless
end LocalStar
