import Rootless_Global.G0bEnergyDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaAddConstant (axis : TreeN) (U : OmegaNode axis → QStar)
    (a : QStar) : OmegaNode axis → QStar :=
  fun v => U v + a

theorem omegaOutFlux_addConstant (axis : TreeN)
    (U : OmegaNode axis → QStar) (a : QStar)
    (v : OmegaNode axis) (c : TreeN) :
    omegaOutFlux axis v (omegaAddConstant axis U a) c =
      omegaOutFlux axis v U c := by
  unfold omegaOutFlux omegaAddConstant
  rw [neg_add, add_add_add_comm, add_neg_cancel, add_zero]

theorem omegaEdgeDrop_addConstant (axis : TreeN)
    (U : OmegaNode axis → QStar) (a : QStar)
    (e : OmegaOrientedEdge axis) :
    omegaEdgeDrop axis (omegaAddConstant axis U a) e =
      omegaEdgeDrop axis U e :=
  omegaOutFlux_addConstant axis U a e.1 e.2

theorem omegaEdgeCost_addConstant (axis : TreeN)
    (U : OmegaNode axis → QStar) (a : QStar)
    (e : OmegaOrientedEdge axis) :
    omegaEdgeCost axis (omegaAddConstant axis U a) e =
      omegaEdgeCost axis U e := by
  unfold omegaEdgeCost
  rw [omegaEdgeDrop_addConstant]

theorem omegaEnergyOn_addConstant (axis : TreeN)
    (U : OmegaNode axis → QStar) (a : QStar)
    (F : List (OmegaOrientedEdge axis)) :
    omegaEnergyOn axis (omegaAddConstant axis U a) F =
      omegaEnergyOn axis U F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaEdgeCost axis (omegaAddConstant axis U a) e +
        omegaEnergyOn axis (omegaAddConstant axis U a) es =
        omegaEdgeCost axis U e + omegaEnergyOn axis U es
      rw [omegaEdgeCost_addConstant, ih]

theorem omegaEnergyBound_addConstant (axis : TreeN)
    (U : OmegaNode axis → QStar) (a M : QStar)
    (h : omegaEnergyBound axis U M) :
    omegaEnergyBound axis (omegaAddConstant axis U a) M := by
  intro F hF
  rw [omegaEnergyOn_addConstant]
  exact h F hF

theorem omegaBoundedEnergy_addConstant (axis : TreeN)
    (U : OmegaNode axis → QStar) (a : QStar)
    (h : omegaBoundedEnergy axis U) :
    omegaBoundedEnergy axis (omegaAddConstant axis U a) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, omegaEnergyBound_addConstant axis U a M hM⟩

theorem omegaFiniteGradient_addConstant (axis : TreeN)
    (U : OmegaNode axis → QStar) (a : QStar)
    (h : omegaFiniteGradient axis U) :
    omegaFiniteGradient axis (omegaAddConstant axis U a) := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, ?_⟩
  intro e he
  rw [omegaEdgeDrop_addConstant]
  exact hF e he

theorem omegaFiniteOutFlux_addConstant (axis : TreeN)
    (v : OmegaNode axis) (U : OmegaNode axis → QStar)
    (a : QStar) (h : omegaFiniteOutFlux axis v U) :
    omegaFiniteOutFlux axis v (omegaAddConstant axis U a) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, ?_⟩
  intro c hc
  rw [omegaOutFlux_addConstant]
  exact hL c hc

end Rootless
end LocalStar

