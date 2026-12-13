import Rootless_Global.G115FiniteInterfaceCurrentBalance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A finite chosen list of outgoing primitive edges at an Ω-center.
No finite degree or exhaustive star is assumed. -/
def omegaMarkedStarEdges (v : OmegaNode TreeN.zero) (cs : List TreeN) :
    List (OmegaOrientedEdge TreeN.zero) :=
  mapL (fun c => (v, c)) cs

/-- Energy of a marked finite outward star, in the original unit edges. -/
def omegaMarkedStarEnergy
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) : QStar :=
  omegaEnergyOn TreeN.zero U (omegaMarkedStarEdges v cs)

/-- The marked energy consists of the actual primitive voltage drops. -/
theorem omegaMarkedStarEnergy_unfold
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaMarkedStarEnergy v cs U =
      sumL (omegaMarkedStarEdges v cs) (omegaEdgeCost TreeN.zero U) := rfl

/-- Marked stars may overlap at vertices; disjointness is needed only
for the interpretation as an edge partition, not for list additivity. -/
theorem omegaMarkedStarEnergy_append
    (v : OmegaNode TreeN.zero) (cs ds : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaMarkedStarEnergy v (appL cs ds) U =
      omegaMarkedStarEnergy v cs U + omegaMarkedStarEnergy v ds U := by
  unfold omegaMarkedStarEnergy omegaMarkedStarEdges
  rw [mapL_appL, omegaEnergyOn_appL]

/-- The selected star has a nonnegative primitive unit-edge energy. -/
theorem omegaMarkedStarEnergy_nonneg
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) :
    𝟘 ≤ omegaMarkedStarEnergy v cs U :=
  omegaEnergyOn_nonneg TreeN.zero U (omegaMarkedStarEdges v cs)

/-- The marked cross energy is symmetric even when the input potentials
are not globally finite-energy potentials. -/
theorem omegaMarkedStarCross_symm
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (U W : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCrossEnergy TreeN.zero (omegaMarkedStarEdges v cs) U W =
      omegaFiniteCrossEnergy TreeN.zero (omegaMarkedStarEdges v cs) W U :=
  omegaFiniteCrossEnergy_comm TreeN.zero (omegaMarkedStarEdges v cs) U W

/-- Marked cross energy is additive under ordered concatenation. -/
theorem omegaMarkedStarCross_append
    (v : OmegaNode TreeN.zero) (cs ds : List TreeN)
    (U W : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCrossEnergy TreeN.zero (omegaMarkedStarEdges v (appL cs ds)) U W =
      omegaFiniteCrossEnergy TreeN.zero (omegaMarkedStarEdges v cs) U W +
        omegaFiniteCrossEnergy TreeN.zero (omegaMarkedStarEdges v ds) U W := by
  unfold omegaMarkedStarEdges
  rw [mapL_appL, omegaFiniteCrossEnergy_appL]

end Rootless
end LocalStar
