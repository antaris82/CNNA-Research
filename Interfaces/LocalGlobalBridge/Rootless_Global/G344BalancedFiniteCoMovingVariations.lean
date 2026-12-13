import Rootless_Global.G343CoMovingRayTraceRigidity
import Rootless_Global.G340BalancedSectorCoMovingDirichlet

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The Kirchhoff hypotheses of a whole finite family follow from the
    already established balanced-sector mean law. The Ω graph is global;
    only the selected child indices refer to a finite sector. -/
theorem omegaBalancedSide_finiteCoMoving_energyGap
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘)
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hChildren : ∀ m, InL m moves → m.children = omegaSelectedChildIndices b)
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F) :
    omegaEnergyOn TreeN.zero
      (fun x => omegaBalancedSidePotential b z label amplitude x +
        omegaFiniteCoMovingPotential moves x) F =
      omegaEnergyOn TreeN.zero
        (omegaBalancedSidePotential b z label amplitude) F +
      omegaEnergyOn TreeN.zero (omegaFiniteCoMovingPotential moves) F := by
  apply omegaFiniteCoMoving_energyGap
    (omegaBalancedSidePotential b z label amplitude) moves F hF
  · intro m hm
    rw [hChildren m hm]
    exact omegaBalancedSide_selectedNodeKirchhoff b z label amplitude hbal m.vertex
  · exact hCover

/-- The balanced-sector reference minimizes finite-observation energy
    over all the specified finite co-moving superpositions. -/
theorem omegaBalancedSide_finiteCoMoving_le_energy
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘)
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hChildren : ∀ m, InL m moves → m.children = omegaSelectedChildIndices b)
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F) :
    omegaEnergyOn TreeN.zero
      (omegaBalancedSidePotential b z label amplitude) F ≤
    omegaEnergyOn TreeN.zero
      (fun x => omegaBalancedSidePotential b z label amplitude x +
        omegaFiniteCoMovingPotential moves x) F := by
  apply omegaFiniteCoMoving_le_energy
    (omegaBalancedSidePotential b z label amplitude) moves F hF
  · intro m hm
    rw [hChildren m hm]
    exact omegaBalancedSide_selectedNodeKirchhoff b z label amplitude hbal m.vertex
  · exact hCover

/-- Finite superpositions for the already constructed rational sector
    dipole, with no new Kirchhoff premise. Interactions remain in E(V). -/
theorem omegaSectorDipole_finiteCoMoving_energyGap
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (moves : List OmegaCoMovingMove)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hChildren : ∀ m, InL m moves →
      m.children = omegaSelectedChildIndices (TreeN.succ b))
    (hCover : ∀ m, InL m moves →
      ∀ e, InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F) :
    omegaEnergyOn TreeN.zero
      (fun x => omegaBalancedSidePotential (TreeN.succ b) z label
        omegaSectorDipole x + omegaFiniteCoMovingPotential moves x) F =
      omegaEnergyOn TreeN.zero
        (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) F +
      omegaEnergyOn TreeN.zero (omegaFiniteCoMovingPotential moves) F := by
  exact omegaBalancedSide_finiteCoMoving_energyGap
    (TreeN.succ b) z label omegaSectorDipole (omegaSectorDipole_balanced b)
    moves F hF hChildren hCover

end Rootless
end LocalStar
