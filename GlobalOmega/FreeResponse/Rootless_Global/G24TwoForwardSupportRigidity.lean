import Rootless_Global.G11ForwardResponse
import Rootless_Global.G23FiniteSaturationRigidity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- Any free minimizer of the two-step terminal problem has its nonzero
-- primitive gradients confined to the two unique directed path edges.

def omegaTwoForwardEdges (v : OmegaNode TreeN.zero) (c d : TreeN) :
    List (OmegaOrientedEdge TreeN.zero) :=
  [(v, c), (omegaStep TreeN.zero v c, d)]

theorem omegaTwoForwardEdges_nodup (v : OmegaNode TreeN.zero) (c d : TreeN) :
    NodupL (omegaTwoForwardEdges v c d) := by
  unfold omegaTwoForwardEdges
  have hne := omega_two_forward_edges_distinct TreeN.zero v c d
  constructor
  · intro h
    cases h with
    | inl he => exact hne he
    | inr he => exact he.elim
  · exact ⟨(fun h => h.elim), trivial⟩

theorem omegaFiniteFreeResponse_twoForward_energy_unique
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse
      [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g U E) :
    E = inv (𝟙 + 𝟙) *
      ((g v + -g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) *
       (g v + -g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d))) := by
  have hC := omegaFiniteFreeResponse_twoForwardEdges_exactEnergy v c d g
  exact TOField.le_antisymm
    (hU.2.2 _ _ hC.1 hC.2.1)
    (hC.2.2 U E hU.1 hU.2.1)

theorem omegaFiniteFreeResponse_twoForward_saturates
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse
      [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g U E) :
    omegaEnergyOn TreeN.zero U (omegaTwoForwardEdges v c d) = E := by
  let w := omegaStep TreeN.zero v c
  let z := omegaStep TreeN.zero w d
  have hE := omegaFiniteFreeResponse_twoForward_energy_unique v c d g U E hU
  have hV : U v = g v := hU.1 v (Or.inl rfl)
  have hZ : U z = g z := hU.1 z (Or.inr (Or.inl rfl))
  have hLow : E ≤ omegaEnergyOn TreeN.zero U (omegaTwoForwardEdges v c d) := by
    rw [hE]
    have hh := omegaRationalMidpoint_min (g v) (g z) (U w)
    rw [omegaRationalMidpoint_energy] at hh
    change inv (𝟙 + 𝟙) * ((g v + -g z) * (g v + -g z)) ≤
      (g v + -U w) * (g v + -U w) +
        (U w + -g z) * (U w + -g z) at hh
    change inv (𝟙 + 𝟙) * ((g v + -g z) * (g v + -g z)) ≤
      (U v + -U w) * (U v + -U w) +
        ((U w + -U z) * (U w + -U z) + 𝟘)
    rw [hV, hZ, add_zero]
    exact hh
  exact TOField.le_antisymm
    (hU.2.1 _ (omegaTwoForwardEdges_nodup v c d)) hLow

theorem omegaFiniteFreeResponse_twoForward_exterior_zero
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse
      [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g U E)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (omegaTwoForwardEdges v c d)) :
    omegaEdgeDrop TreeN.zero U e = 𝟘 := by
  exact omegaEnergyBound_saturated_exterior_zero TreeN.zero U E
    (omegaTwoForwardEdges v c d) (omegaTwoForwardEdges_nodup v c d)
    hU.2.1 (omegaFiniteFreeResponse_twoForward_saturates v c d g U E hU) e he

theorem omegaFiniteFreeResponse_twoForward_gradientFinite
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse
      [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g U E) :
    omegaFiniteGradient TreeN.zero U := by
  exact omegaEnergyBound_saturated_finiteGradient TreeN.zero U E
    (omegaTwoForwardEdges v c d) (omegaTwoForwardEdges_nodup v c d)
    hU.2.1 (omegaFiniteFreeResponse_twoForward_saturates v c d g U E hU)

end Rootless
end LocalStar
