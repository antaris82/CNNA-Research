import Rootless_Global.G113IndependentBoundaryFlux
import Rootless_Global.G105MultiRegionEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Cross energy is exactly additive on an appended finite edge list.
    This is bookkeeping even with overlap; a primitive network interprets
    it without double counting only under edge disjointness. -/
theorem omegaFiniteCrossEnergy_appL
    (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (U W : OmegaNode axis → QStar) :
    omegaFiniteCrossEnergy axis (appL F G) U W =
      omegaFiniteCrossEnergy axis F U W +
        omegaFiniteCrossEnergy axis G U W := by
  unfold omegaFiniteCrossEnergy
  rw [sumL_appL]

/-- Sufficient gluing criterion: if a single potential is a free minimizer
    on each edge region with the SAME boundary trace, it minimizes the sum.
    Separate regional minimizers with inconsistent shared traces do NOT
    satisfy this theorem's hypotheses. -/
theorem omegaFiniteRegion_commonMinimum_glues
    (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop)
    (data U : OmegaNode axis → QStar)
    (hF : omegaFiniteDirichletLeast axis F B data U)
    (hG : omegaFiniteDirichletLeast axis G B data U) :
    omegaFiniteDirichletLeast axis (appL F G) B data U := by
  refine ⟨hF.1, ?_⟩
  intro V hV
  calc
    omegaEnergyOn axis U (appL F G) =
        omegaEnergyOn axis U F + omegaEnergyOn axis U G :=
      omegaEnergyOn_appL axis U F G
    _ ≤ omegaEnergyOn axis V F + omegaEnergyOn axis V G :=
      add_le_add (hF.2 V hV) (hG.2 V hV)
    _ = omegaEnergyOn axis V (appL F G) :=
      (omegaEnergyOn_appL axis V F G).symm

/-- Weak Kirchhoff law for finite primitive overlapping vertex regions:
    the two regional dual current functionals cancel on variations
    vanishing on the prescribed outer boundary. This is NOT an infinite
    pointwise sum of currents. -/
theorem omegaFiniteRegion_dualCurrent_balance
    (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop)
    (data U W : OmegaNode axis → QStar)
    (hLeast : omegaFiniteDirichletLeast axis (appL F G) B data U)
    (hW : ∀ v, B v → W v = 𝟘) :
    omegaFiniteCrossEnergy axis F U W +
      omegaFiniteCrossEnergy axis G U W = 𝟘 := by
  have h := omegaFiniteDirichletLeast_orthogonal axis (appL F G)
    B data U W hLeast hW
  rw [omegaFiniteCrossEnergy_appL] at h
  exact h

/-- Independent global Ω solution supplies the exact finite primitive
    weak current balance on its computed hull, with arbitrary test fields. -/
theorem omegaIndependent_hullDualCurrent_balance
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U W : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hW : ∀ v, InL v vs → W v = 𝟘) :
    omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U W = 𝟘 :=
  omegaFiniteFreeResponse_computedHull_orthogonal anchor vs g U E hU W hW

/-- Exact energy-gap (Pythagorean) identity for an arbitrary competitor on
    one primitive finite edge region. No chart, infinite Kirchhoff sum or
    freestanding operator assumption is involved. -/
theorem omegaFiniteRegion_energy_pythagorean
    (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop)
    (data U V : OmegaNode axis → QStar)
    (hLeast : omegaFiniteDirichletLeast axis F B data U)
    (hV : ∀ v, B v → V v = data v) :
    omegaEnergyOn axis V F =
      omegaEnergyOn axis U F +
        omegaEnergyOn axis (fun v => V v + -U v) F := by
  let W : OmegaNode axis → QStar := fun v => V v + -U v
  have hW : ∀ v, B v → W v = 𝟘 := by
    intro v hv
    change V v + -U v = 𝟘
    rw [hV v hv, hLeast.1 v hv, add_neg_cancel]
  have hOrth := omegaFiniteDirichletLeast_orthogonal axis F B data U W hLeast hW
  have hPoint : (fun v => U v + (𝟙 : QStar) * W v) = V := by
    funext v
    change U v + (𝟙 : QStar) * (V v + -U v) = V v
    rw [one_mul, add_comm (V v) (-U v), ← add_assoc,
      add_neg_cancel, zero_add]
  have hEnergy := omegaEnergyOn_add_scaled axis F U W 𝟙
  have hone : (𝟙 : QStar) * 𝟙 = 𝟙 := one_mul _
  rw [hPoint, hOrth, mul_zero, add_zero, hone, one_mul] at hEnergy
  exact hEnergy

end Rootless
end LocalStar
