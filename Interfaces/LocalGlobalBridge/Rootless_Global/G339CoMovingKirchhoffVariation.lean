import Rootless_Global.G338CoMovingPrimitiveVariation
import Rootless_Global.G272BalancedAmplitudeBounds
import Rootless_Global.G70FiniteOrthogonality

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSelectedNodeKirchhoff (U : OmegaNode TreeN.zero → QStar)
    (v : OmegaNode TreeN.zero) (cs : List TreeN) : Prop :=
  omegaEdgeDrop TreeN.zero U
    (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) =
  sumL cs (fun c => omegaEdgeDrop TreeN.zero U (v, c))

theorem omegaCoMovingCrossEnergy_zero
    (U : OmegaNode TreeN.zero → QStar) (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar)
    (hK : omegaSelectedNodeKirchhoff U v cs) :
    omegaFiniteCrossEnergy TreeN.zero (omegaCoMovingCenterEdges v cs)
      U (omegaCoMovingPotential v cs t) = 𝟘 := by
  unfold omegaFiniteCrossEnergy omegaCoMovingCenterEdges
  change omegaEdgeDrop TreeN.zero U
      (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) *
      omegaEdgeDrop TreeN.zero (omegaCoMovingPotential v cs t)
        (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) +
      sumL (omegaSiblingEdges v cs) (fun e =>
        omegaEdgeDrop TreeN.zero U e *
          omegaEdgeDrop TreeN.zero (omegaCoMovingPotential v cs t) e) = 𝟘
  unfold omegaSiblingEdges
  rw [omegaSiblingSumMap, omegaCoMovingPotential_incoming_drop v cs hcs t]
  have hS : sumL cs (fun c => omegaEdgeDrop TreeN.zero U (v, c) *
        omegaEdgeDrop TreeN.zero (omegaCoMovingPotential v cs t) (v, c)) =
      sumL cs (fun c => omegaEdgeDrop TreeN.zero U (v, c) * t) := by
    apply sumL_congr
    intro c hc
    rw [omegaCoMovingPotential_selected_drop v cs hcs t c hc]
  rw [hS, sumL_mul_right]
  change omegaEdgeDrop TreeN.zero U
    (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) =
      sumL cs (fun c => omegaEdgeDrop TreeN.zero U (v, c)) at hK
  rw [← hK, mul_neg, neg_add_cancel]

theorem omegaCoMovingEnergyGap_onStar
    (U : OmegaNode TreeN.zero → QStar) (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar)
    (hK : omegaSelectedNodeKirchhoff U v cs) :
    omegaEnergyOn TreeN.zero
      (fun x => U x + (𝟙 : QStar) * omegaCoMovingPotential v cs t x)
      (omegaCoMovingCenterEdges v cs) =
      omegaEnergyOn TreeN.zero U (omegaCoMovingCenterEdges v cs) +
        (t * t + natCast (countL cs) * (t * t)) := by
  have h := omegaEnergyOn_add_scaled TreeN.zero
    (omegaCoMovingCenterEdges v cs) U (omegaCoMovingPotential v cs t) 𝟙
  rw [omegaCoMovingCrossEnergy_zero U v cs hcs t hK,
    mul_zero, add_zero,
    omegaCoMovingPotential_energyOn v cs hcs t] at h
  simp only [one_mul] at h ⊢
  exact h

theorem omegaCoMovingEnergyGap_onAnyCover
    (U : OmegaNode TreeN.zero → QStar) (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar)
    (hK : omegaSelectedNodeKirchhoff U v cs)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hCover : ∀ e, InL e (omegaCoMovingCenterEdges v cs) → InL e F) :
    omegaEnergyOn TreeN.zero
      (fun x => U x + (𝟙 : QStar) * omegaCoMovingPotential v cs t x) F =
      omegaEnergyOn TreeN.zero U F +
        (t * t + natCast (countL cs) * (t * t)) := by
  let W := omegaCoMovingPotential v cs t
  let S := omegaCoMovingCenterEdges v cs
  have hS : NodupL S := omegaCoMovingCenterEdges_nodup v cs hcs
  have hOutside : ∀ e, ¬ InL e S → omegaEdgeDrop TreeN.zero W e = 𝟘 :=
    omegaCoMovingPotential_outside_drop v cs t
  have hCross : omegaFiniteCrossEnergy TreeN.zero F U W = 𝟘 := by
    have hh : omegaFiniteCrossEnergy TreeN.zero S U W =
        omegaFiniteCrossEnergy TreeN.zero F U W := by
      unfold omegaFiniteCrossEnergy
      apply sumL_sub_carrier hS hF hCover
      intro e _ he
      rw [hOutside e he, mul_zero]
    rw [← hh]
    exact omegaCoMovingCrossEnergy_zero U v cs hcs t hK
  have hW : omegaEnergyOn TreeN.zero W F =
      t * t + natCast (countL cs) * (t * t) := by
    have hh : omegaEnergyOn TreeN.zero W S = omegaEnergyOn TreeN.zero W F := by
      unfold omegaEnergyOn
      apply sumL_sub_carrier hS hF hCover
      intro e _ he
      unfold omegaEdgeCost
      rw [hOutside e he, zero_mul]
    rw [← hh]
    exact omegaCoMovingPotential_energyOn v cs hcs t
  have h := omegaEnergyOn_add_scaled TreeN.zero F U W 𝟙
  rw [hCross, mul_zero, add_zero, hW] at h
  simp only [one_mul] at h ⊢
  exact h

end Rootless
end LocalStar
