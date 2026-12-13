import Rootless_Global.G0sFiniteDirichletScope
import Foundation.Algebra

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaFiniteCrossEnergy (axis : TreeN)
    (F : List (OmegaOrientedEdge axis))
    (U V : OmegaNode axis → QStar) : QStar :=
  sumL F (fun e => omegaEdgeDrop axis U e * omegaEdgeDrop axis V e)

theorem omegaFiniteCrossEnergy_comm (axis : TreeN)
    (F : List (OmegaOrientedEdge axis))
    (U V : OmegaNode axis → QStar) :
    omegaFiniteCrossEnergy axis F U V = omegaFiniteCrossEnergy axis F V U := by
  unfold omegaFiniteCrossEnergy
  apply sumL_congr
  intro e _
  exact mul_comm _ _

theorem omegaEdgeDrop_add_scaled (axis : TreeN)
    (U V : OmegaNode axis → QStar) (a : QStar)
    (e : OmegaOrientedEdge axis) :
    omegaEdgeDrop axis (fun x => U x + a * V x) e =
      omegaEdgeDrop axis U e + a * omegaEdgeDrop axis V e := by
  unfold omegaEdgeDrop omegaOutFlux
  rw [neg_add, ← mul_neg, add_add_add_comm, ← left_distrib]

theorem omegaEnergyOn_add_scaled (axis : TreeN)
    (F : List (OmegaOrientedEdge axis))
    (U V : OmegaNode axis → QStar) (a : QStar) :
    omegaEnergyOn axis (fun x => U x + a * V x) F =
      omegaEnergyOn axis U F +
        (a + a) * omegaFiniteCrossEnergy axis F U V +
        (a * a) * omegaEnergyOn axis V F := by
  unfold omegaEnergyOn omegaFiniteCrossEnergy
  calc
    sumL F (omegaEdgeCost axis (fun x => U x + a * V x)) =
        sumL F (fun e =>
          (omegaEdgeDrop axis U e * omegaEdgeDrop axis U e +
            (a + a) * (omegaEdgeDrop axis U e * omegaEdgeDrop axis V e)) +
          (a * a) * (omegaEdgeDrop axis V e * omegaEdgeDrop axis V e)) := by
      apply sumL_congr
      intro e _
      unfold omegaEdgeCost
      rw [omegaEdgeDrop_add_scaled, LocalStar.add_mul_self,
        mul_left_comm (omegaEdgeDrop axis U e) a,
        ← mul_assoc (𝟙 + 𝟙) a, LocalStar.two_mul',
        mul_mul_mul_comm a (omegaEdgeDrop axis V e) a (omegaEdgeDrop axis V e)]
    _ = sumL F (omegaEdgeCost axis U) +
        (a + a) * sumL F (fun e => omegaEdgeDrop axis U e * omegaEdgeDrop axis V e) +
        (a * a) * sumL F (omegaEdgeCost axis V) := by
      rw [sumL_add, sumL_add, sumL_mul_left, sumL_mul_left]
      rfl

theorem omegaFiniteDirichletLeast_of_orthogonal (axis : TreeN)
    (F : List (OmegaOrientedEdge axis)) (B : OmegaNode axis → Prop)
    (g U : OmegaNode axis → QStar)
    (htrace : ∀ v, B v → U v = g v)
    (horth : ∀ V : OmegaNode axis → QStar,
      (∀ v, B v → V v = 𝟘) → omegaFiniteCrossEnergy axis F U V = 𝟘) :
    omegaFiniteDirichletLeast axis F B g U := by
  constructor
  · exact htrace
  · intro V hV
    let D : OmegaNode axis → QStar := fun x => V x + -U x
    have hD : ∀ v, B v → D v = 𝟘 := by
      intro v hv
      change V v + -U v = 𝟘
      rw [hV v hv, htrace v hv, add_neg_cancel]
    have hcross : omegaFiniteCrossEnergy axis F U D = 𝟘 := horth D hD
    have hfun : (fun x => U x + (𝟙 : QStar) * D x) = V := by
      funext x
      change U x + (𝟙 : QStar) * (V x + -U x) = V x
      rw [one_mul, add_left_comm, add_neg_cancel, add_zero]
    have hgap := omegaEnergyOn_add_scaled axis F U D 𝟙
    rw [hfun, hcross, mul_zero, add_zero] at hgap
    have hone : (𝟙 : QStar) * 𝟙 = 𝟙 := one_mul _
    rw [hone, one_mul] at hgap
    rw [hgap]
    have hn := omegaEnergyOn_nonneg axis D F
    have hh := add_le_add_left (omegaEnergyOn axis U F) hn
    rw [add_zero] at hh
    exact hh

end Rootless
end LocalStar
