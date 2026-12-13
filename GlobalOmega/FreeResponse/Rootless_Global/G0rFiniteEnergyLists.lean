import Rootless_Global.G0j2GlobalEnergyCore

open ListOps

namespace LocalStar
namespace Rootless

/-- On genuine primitive Ω-edges the finite energy is additive over
concatenated lists; this is a statement about lists, not response gluing. -/
theorem omegaEnergyOn_appL (axis : TreeN) (U : OmegaNode axis → QStar)
    (F G : List (OmegaOrientedEdge axis)) :
    omegaEnergyOn axis U (appL F G) =
      omegaEnergyOn axis U F + omegaEnergyOn axis U G := by
  change sumL (appL F G) (omegaEdgeCost axis U) =
    sumL F (omegaEdgeCost axis U) + sumL G (omegaEdgeCost axis U)
  exact sumL_appL F G (omegaEdgeCost axis U)

/-- Re-enumeration of a duplicate-free primitive edge support does not
change its unit-conductance Ω-energy. -/
theorem omegaEnergyOn_perm (axis : TreeN) (U : OmegaNode axis → QStar)
    (F G : List (OmegaOrientedEdge axis))
    (hF : NodupL F) (hG : NodupL G)
    (same : ∀ e, InL e F ↔ InL e G) :
    omegaEnergyOn axis U F = omegaEnergyOn axis U G := by
  change sumL F (omegaEdgeCost axis U) = sumL G (omegaEdgeCost axis U)
  exact sumL_perm hF hG same (omegaEdgeCost axis U)

/-- Ω-energy on a finite edge list sees only its actual endpoints.
No finite-support or global-energy boundedness hypothesis is needed. -/
theorem omegaEnergyOn_endpoints_congr (axis : TreeN)
    (U V : OmegaNode axis → QStar)
    (F : List (OmegaOrientedEdge axis))
    (h : ∀ e, InL e F →
      U e.1 = V e.1 ∧
      U (omegaStep axis e.1 e.2) = V (omegaStep axis e.1 e.2)) :
    omegaEnergyOn axis U F = omegaEnergyOn axis V F := by
  unfold omegaEnergyOn
  apply sumL_congr
  intro e he
  unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
  rw [(h e he).1, (h e he).2]

end Rootless
end LocalStar
