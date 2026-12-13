import Rootless_Global.G0aFiniteFluxGate
import Foundation.ListSums

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

abbrev OmegaOrientedEdge (axis : TreeN) : Type :=
  OmegaNode axis × TreeN

def omegaEdgeDrop (axis : TreeN) (U : OmegaNode axis → QStar)
    (e : OmegaOrientedEdge axis) : QStar :=
  omegaOutFlux axis e.1 U e.2

def omegaEdgeCost (axis : TreeN) (U : OmegaNode axis → QStar)
    (e : OmegaOrientedEdge axis) : QStar :=
  omegaEdgeDrop axis U e * omegaEdgeDrop axis U e

def omegaEnergyOn (axis : TreeN) (U : OmegaNode axis → QStar)
    (F : List (OmegaOrientedEdge axis)) : QStar :=
  sumL F (omegaEdgeCost axis U)

theorem omegaEnergyOn_nonneg (axis : TreeN) (U : OmegaNode axis → QStar)
    (F : List (OmegaOrientedEdge axis)) :
    𝟘 ≤ omegaEnergyOn axis U F := by
  unfold omegaEnergyOn
  apply sumL_nonneg
  intro e _
  unfold omegaEdgeCost
  exact mul_self_nonneg _

theorem omegaEnergyOn_swap (axis : TreeN) (U : OmegaNode axis → QStar)
    (e f : OmegaOrientedEdge axis) (L : List (OmegaOrientedEdge axis)) :
    omegaEnergyOn axis U (e :: f :: L) =
      omegaEnergyOn axis U (f :: e :: L) := by
  change omegaEdgeCost axis U e +
      (omegaEdgeCost axis U f + sumL L (omegaEdgeCost axis U)) =
      omegaEdgeCost axis U f +
      (omegaEdgeCost axis U e + sumL L (omegaEdgeCost axis U))
  calc
    omegaEdgeCost axis U e +
        (omegaEdgeCost axis U f + sumL L (omegaEdgeCost axis U)) =
        (omegaEdgeCost axis U e + omegaEdgeCost axis U f) +
          sumL L (omegaEdgeCost axis U) :=
      (add_assoc _ _ _).symm
    _ = (omegaEdgeCost axis U f + omegaEdgeCost axis U e) +
          sumL L (omegaEdgeCost axis U) := by
      rw [add_comm (omegaEdgeCost axis U e) (omegaEdgeCost axis U f)]
    _ = omegaEdgeCost axis U f +
        (omegaEdgeCost axis U e + sumL L (omegaEdgeCost axis U)) :=
      add_assoc _ _ _

theorem omegaEdgeDrop_const (axis : TreeN) (a : QStar)
    (e : OmegaOrientedEdge axis) :
    omegaEdgeDrop axis (fun _ => a) e = 𝟘 := by
  unfold omegaEdgeDrop omegaOutFlux
  exact add_neg_cancel a

theorem omegaEnergyOn_const (axis : TreeN) (a : QStar)
    (F : List (OmegaOrientedEdge axis)) :
    omegaEnergyOn axis (fun _ => a) F = 𝟘 := by
  unfold omegaEnergyOn
  apply sumL_eq_zero
  intro e _
  unfold omegaEdgeCost
  rw [omegaEdgeDrop_const axis a e]
  exact zero_mul _

def omegaEnergyBound (axis : TreeN) (U : OmegaNode axis → QStar)
    (M : QStar) : Prop :=
  ∀ F : List (OmegaOrientedEdge axis), NodupL F →
    omegaEnergyOn axis U F ≤ M

theorem omegaEnergyBound_nonneg (axis : TreeN)
    (U : OmegaNode axis → QStar) (M : QStar)
    (h : omegaEnergyBound axis U M) : 𝟘 ≤ M := by
  have hnil : NodupL ([] : List (OmegaOrientedEdge axis)) := trivial
  have hs := h [] hnil
  change (𝟘 : QStar) ≤ M at hs
  exact hs

def omegaBoundedEnergy (axis : TreeN) (U : OmegaNode axis → QStar) : Prop :=
  ∃ M : QStar, omegaEnergyBound axis U M

theorem omegaBoundedEnergy_const (axis : TreeN) (a : QStar) :
    omegaBoundedEnergy axis (fun _ => a) := by
  refine ⟨𝟘, ?_⟩
  intro F _
  rw [omegaEnergyOn_const axis a F]
  exact TOField.le_refl _

def omegaFiniteGradient (axis : TreeN) (U : OmegaNode axis → QStar) : Prop :=
  ∃ F : List (OmegaOrientedEdge axis),
    ∀ e, ¬ InL e F → omegaEdgeDrop axis U e = 𝟘

theorem omegaFiniteGradient_const (axis : TreeN) (a : QStar) :
    omegaFiniteGradient axis (fun _ => a) := by
  refine ⟨[], ?_⟩
  intro e _
  exact omegaEdgeDrop_const axis a e

theorem omegaFiniteGradient_local_flux (axis : TreeN)
    (U : OmegaNode axis → QStar)
    (h : omegaFiniteGradient axis U) (v : OmegaNode axis) :
    omegaFiniteOutFlux axis v U := by
  obtain ⟨F, hF⟩ := h
  refine ⟨mapL (fun e : OmegaOrientedEdge axis => e.2) F, ?_⟩
  intro c hc
  change omegaEdgeDrop axis U (v, c) = 𝟘
  apply hF
  intro he
  exact hc (inL_mapL (fun e : OmegaOrientedEdge axis => e.2) he)

theorem omegaLayerVoltage_not_finite_gradient (axis : TreeN)
    (v : OmegaNode axis) :
    ¬ omegaFiniteGradient axis (omegaLayerVoltage axis v) := by
  intro h
  exact (omegaLayerVoltage_not_finite axis v)
    (omegaFiniteGradient_local_flux axis (omegaLayerVoltage axis v) h v)

theorem omegaEnergyOn_singleton (axis : TreeN)
    (U : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis) :
    omegaEnergyOn axis U [e] = omegaEdgeCost axis U e := by
  change omegaEdgeCost axis U e + (𝟘 : QStar) = omegaEdgeCost axis U e
  exact add_zero _

theorem omegaLayer_singleton_energy (axis : TreeN) (v : OmegaNode axis)
    (c : TreeN) :
    omegaEnergyOn axis (omegaLayerVoltage axis v) [(v, c)] = 𝟙 := by
  rw [omegaEnergyOn_singleton]
  have hd : omegaEdgeDrop axis (omegaLayerVoltage axis v) (v, c) = 𝟙 :=
    omega_unit_outFlux axis v (omegaLayerVoltage axis v)
      (omegaLayerVoltage_self axis v)
      (omegaLayerVoltage_children axis v) c
  unfold omegaEdgeCost
  rw [hd]
  exact one_mul _

end Rootless
end LocalStar

