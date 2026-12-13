import Rootless_Global.G0j51UniformFiniteGradientClosure
import Rootless_Global.G295OneEdgeExactGlobalEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFiniteGradientEnergy_isLUB
    (W : OmegaNode TreeN.zero → TreeR QStar)
    (S : List (OmegaOrientedEdge TreeN.zero)) (hS : NodupL S)
    (hSupport : ∀ e, ¬ InL e S → omegaRealEdgeDrop W e = 𝟘) :
    TreeR.IsLUB (OmegaRealSampleEnergySet W) (omegaRealEnergyOn W S) := by
  constructor
  · intro x hx
    obtain ⟨F, hF, rfl⟩ := hx
    exact omegaRealEnergyOn_le_support W S F hS hF hSupport
  · intro y hy
    exact hy _ ⟨S, hS, rfl⟩

theorem omegaPinnedRealEdgewiseConverges_energyOn
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealEdgewiseConverges V L)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo (fun n => omegaRealEnergyOn (V n).potential F)
      (omegaRealEnergyOn L.potential F) := by
  induction F with
  | nil => exact omegaRealConverges_constant 𝟘
  | cons e F ih =>
    have he := h e
    have hc := TreeR.converges_mul he he
    exact TreeR.converges_add hc ih

theorem omegaPinnedRealUniformFiniteGradient_energyLimit
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (S : List (OmegaOrientedEdge TreeN.zero)) (hS : NodupL S)
    (hSupport : ∀ n e, ¬ InL e S → omegaRealEdgeDrop (V n).potential e = 𝟘)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L) :
    (∀ n, TreeR.IsLUB (OmegaRealSampleEnergySet (V n).potential)
      (omegaRealEnergyOn (V n).potential S)) ∧
    TreeR.IsLUB (OmegaRealSampleEnergySet L.potential) (omegaRealEnergyOn L.potential S) ∧
    TreeR.ConvergesTo (fun n => omegaRealEnergyOn (V n).potential S)
      (omegaRealEnergyOn L.potential S) := by
  constructor
  · intro n
    exact omegaFiniteGradientEnergy_isLUB (V n).potential S hS (hSupport n)
  · constructor
    · exact omegaFiniteGradientEnergy_isLUB L.potential S hS
        (omegaPinnedRealUniformGradientSupport_limit V L S hSupport hEdge)
    · exact omegaPinnedRealEdgewiseConverges_energyOn V L hEdge S

theorem omegaPinnedRealStrongFiniteSupport_energyLimit
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (S : List (OmegaOrientedEdge TreeN.zero)) (hS : NodupL S)
    (hSupport : ∀ n e, ¬ InL e S → omegaRealEdgeDrop (V n).potential e = 𝟘)
    (hStrong : OmegaPinnedRealStrongConverges V L) :
    (∀ n, TreeR.IsLUB (OmegaRealSampleEnergySet (V n).potential)
      (omegaRealEnergyOn (V n).potential S)) ∧
    TreeR.IsLUB (OmegaRealSampleEnergySet L.potential) (omegaRealEnergyOn L.potential S) ∧
    TreeR.ConvergesTo (fun n => omegaRealEnergyOn (V n).potential S)
      (omegaRealEnergyOn L.potential S) :=
  omegaPinnedRealUniformFiniteGradient_energyLimit V L S hS hSupport
    (omegaPinnedRealStrongConverges_edgewise V L hStrong)

end Rootless
end LocalStar
