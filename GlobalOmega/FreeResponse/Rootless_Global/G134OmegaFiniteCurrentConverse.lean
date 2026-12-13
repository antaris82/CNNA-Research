import Rootless_Global.G115FiniteInterfaceCurrentBalance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- **Finite weak-current balance iff Dirichlet minimum** on the concatenated
primitive edge list. This reuses the already formalized one-region
orthogonality/minimization equivalence from G70 instead of restating its
proof. Physical edge unions must additionally be duplicate-free. -/
theorem omegaFiniteInterface_balance_iff_minimum
    (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (data U : OmegaNode axis → QStar)
    (hTrace : ∀ v, B v → U v = data v) :
    omegaFiniteDirichletLeast axis (appL F G) B data U ↔
      ∀ W : OmegaNode axis → QStar,
        (∀ v, B v → W v = 𝟘) →
        omegaFiniteCrossEnergy axis F U W +
          omegaFiniteCrossEnergy axis G U W = 𝟘 := by
  constructor
  · intro hLeast W hW
    exact omegaFiniteRegion_dualCurrent_balance axis F G B data U W hLeast hW
  · intro hCurrent
    apply omegaFiniteDirichletLeast_of_orthogonal axis (appL F G) B data U hTrace
    intro W hW
    rw [omegaFiniteCrossEnergy_appL]
    exact hCurrent W hW

end Rootless
end LocalStar
