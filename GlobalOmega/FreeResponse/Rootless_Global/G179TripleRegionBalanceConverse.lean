import Rootless_Global.G164InterfaceBalanceIff
import Rootless_Global.G126TripleRegionVariationalBalance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The variational converse of G126: for a FIXED global potential,
    a three-region finite energy is minimal exactly when the three
    weak regional currents sum to zero on all zero-boundary tests.
    Overlapping primitive edge lists are counted WITH multiplicity. -/
theorem omegaFiniteRegion_threeLeast_iff_balance
    (axis : TreeN) (F G H : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (g U : OmegaNode axis → QStar)
    (htrace : ∀ x, B x → U x = g x) :
    omegaFiniteDirichletLeast axis (appL (appL F G) H) B g U ↔
      ∀ W : OmegaNode axis → QStar, (∀ x, B x → W x = 𝟘) →
        (omegaFiniteCrossEnergy axis F U W +
          omegaFiniteCrossEnergy axis G U W) +
          omegaFiniteCrossEnergy axis H U W = 𝟘 := by
  constructor
  · intro hleast W hW
    exact omegaFiniteRegion_threeDualBalance axis F G H B g U W hleast hW
  · intro hbalance
    apply omegaFiniteDirichletLeast_of_orthogonal axis
      (appL (appL F G) H) B g U htrace
    intro W hW
    rw [omegaFiniteCrossEnergy_threeRegions]
    exact hbalance W hW

/-- Parentheses of the three-region decomposition cannot affect the
    primitive minimizer, because appL is provably associative. -/
theorem omegaFiniteRegion_threeLeast_reassociate
    (axis : TreeN) (F G H : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (g U : OmegaNode axis → QStar) :
    omegaFiniteDirichletLeast axis (appL (appL F G) H) B g U ↔
      omegaFiniteDirichletLeast axis (appL F (appL G H)) B g U := by
  rw [appL_assoc]

/-- Minimality gives the same weak current balance with the alternative
    grouping. The equation concerns finite edge lists, not infinite sums. -/
theorem omegaFiniteRegion_threeBalance_rightGrouped
    (axis : TreeN) (F G H : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (g U W : OmegaNode axis → QStar)
    (hleast : omegaFiniteDirichletLeast axis (appL F (appL G H)) B g U)
    (hW : ∀ x, B x → W x = 𝟘) :
    omegaFiniteCrossEnergy axis F U W +
      (omegaFiniteCrossEnergy axis G U W +
        omegaFiniteCrossEnergy axis H U W) = 𝟘 := by
  have h := omegaFiniteDirichletLeast_orthogonal axis
    (appL F (appL G H)) B g U W hleast hW
  rw [omegaFiniteCrossEnergy_appL, omegaFiniteCrossEnergy_appL] at h
  exact h

end Rootless
end LocalStar
