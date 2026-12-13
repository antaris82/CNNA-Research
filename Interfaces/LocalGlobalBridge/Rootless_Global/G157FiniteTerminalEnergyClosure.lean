import Rootless_Global.G0j58ExplicitRationalEdgeClosure
import Rootless_Global.G112FiniteGradientFreeResponse

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFixedTerminalRationalStages_uniformFiniteGradient
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (vs : List (OmegaNode TreeN.zero))
    (D : OmegaPinnedRealExactRationalPotentialStages V)
    (hResponse : ∀ n : TreeN, ∃ g E,
      OmegaFiniteFreeResponse vs g (D.rational n) E) :
    OmegaPinnedRealUniformFiniteGradient V := by
  refine ⟨omegaComputedTerminalHullEdges anchor vs, ?_⟩
  intro n e he
  obtain ⟨g, E, hU⟩ := hResponse n
  have hV : (V n).potential = fun v => TreeR.ofQ (D.rational n v) := by
    funext v
    exact D.potential_eq n v
  rw [hV, omegaRealEdgeDrop_ofQ]
  rw [omegaFreeResponse_computedHull_exterior_zero anchor vs g
    (D.rational n) E hU e he, TreeR.ofQ_zero]

theorem omegaFixedTerminalRationalCauchy_strongFiniteExists
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (vs : List (OmegaNode TreeN.zero))
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealExactRationalPotentialStages V)
    (hResponse : ∀ n : TreeN, ∃ g E,
      OmegaFiniteFreeResponse vs g (D.rational n) E) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L ∧ OmegaPinnedRealFiniteGradient L := by
  exact omegaPinnedRealEnergyCauchy_strongFiniteExists_of_pointwiseRational
    V μ hCauchy (omegaPinnedRealExactRationalStages_pointwise V D)
    (omegaFixedTerminalRationalStages_uniformFiniteGradient V vs D hResponse)


theorem omegaFixedTerminalRationalStages_outsideHull
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (vs : List (OmegaNode TreeN.zero))
    (D : OmegaPinnedRealExactRationalPotentialStages V)
    (hResponse : ∀ n : TreeN, ∃ g E,
      OmegaFiniteFreeResponse vs g (D.rational n) E)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (omegaComputedTerminalHullEdges anchor vs)) :
    omegaRealEdgeDrop (V n).potential e = 𝟘 := by
  obtain ⟨g, E, hU⟩ := hResponse n
  have hV : (V n).potential = fun v => TreeR.ofQ (D.rational n v) := by
    funext v
    exact D.potential_eq n v
  rw [hV, omegaRealEdgeDrop_ofQ]
  rw [omegaFreeResponse_computedHull_exterior_zero anchor vs g
    (D.rational n) E hU e he, TreeR.ofQ_zero]

theorem omegaFixedTerminalRationalCauchy_strongHullLimit
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (vs : List (OmegaNode TreeN.zero))
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealExactRationalPotentialStages V)
    (hResponse : ∀ n : TreeN, ∃ g E,
      OmegaFiniteFreeResponse vs g (D.rational n) E) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L ∧
      ∀ e, ¬ InL e (omegaComputedTerminalHullEdges anchor vs) →
        omegaRealEdgeDrop L.potential e = 𝟘 := by
  obtain ⟨L, hL, _⟩ :=
    omegaFixedTerminalRationalCauchy_strongFiniteExists V vs μ hCauchy D hResponse
  refine ⟨L, hL, ?_⟩
  intro e he
  exact omegaPinnedRealUniformGradientSupport_limit V L
    (omegaComputedTerminalHullEdges anchor vs)
    (omegaFixedTerminalRationalStages_outsideHull V vs D hResponse)
    (omegaPinnedRealStrongConverges_edgewise V L hL) e he

end Rootless
end LocalStar
