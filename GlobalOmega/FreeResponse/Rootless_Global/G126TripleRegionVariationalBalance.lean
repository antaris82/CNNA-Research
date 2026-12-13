import Rootless_Global.G115FiniteInterfaceCurrentBalance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteCrossEnergy_threeRegions
    (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis))
    (U W : OmegaNode axis → QStar) :
    omegaFiniteCrossEnergy axis (appL (appL F G) H) U W =
      (omegaFiniteCrossEnergy axis F U W +
       omegaFiniteCrossEnergy axis G U W) +
       omegaFiniteCrossEnergy axis H U W := by
  rw [omegaFiniteCrossEnergy_appL, omegaFiniteCrossEnergy_appL]

theorem omegaFiniteRegion_threeCommonMinima_glue
    (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop)
    (data U : OmegaNode axis → QStar)
    (hF : omegaFiniteDirichletLeast axis F B data U)
    (hG : omegaFiniteDirichletLeast axis G B data U)
    (hH : omegaFiniteDirichletLeast axis H B data U) :
    omegaFiniteDirichletLeast axis (appL (appL F G) H) B data U := by
  exact omegaFiniteRegion_commonMinimum_glues axis (appL F G) H B data U
    (omegaFiniteRegion_commonMinimum_glues axis F G B data U hF hG) hH

theorem omegaFiniteRegion_threeDualBalance
    (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop)
    (data U W : OmegaNode axis → QStar)
    (hLeast : omegaFiniteDirichletLeast axis (appL (appL F G) H) B data U)
    (hW : ∀ v, B v → W v = 𝟘) :
    (omegaFiniteCrossEnergy axis F U W +
      omegaFiniteCrossEnergy axis G U W) +
        omegaFiniteCrossEnergy axis H U W = 𝟘 := by
  have h := omegaFiniteDirichletLeast_orthogonal axis
    (appL (appL F G) H) B data U W hLeast hW
  rw [omegaFiniteCrossEnergy_threeRegions] at h
  exact h

end Rootless
end LocalStar
