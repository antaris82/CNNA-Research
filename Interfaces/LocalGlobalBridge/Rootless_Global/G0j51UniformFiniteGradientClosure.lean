import Rootless_Global.G0j50UniformFiniteCoreCriterion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaPinnedRealUniformFiniteGradient
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor) : Prop :=
  ∃ S : List (OmegaOrientedEdge TreeN.zero),
    ∀ n : TreeN, ∀ e : OmegaOrientedEdge TreeN.zero,
      ¬ InL e S → omegaRealEdgeDrop (V n).potential e = 𝟘

def OmegaPinnedRealFiniteGradient
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) : Prop :=
  ∃ S : List (OmegaOrientedEdge TreeN.zero),
    ∀ e : OmegaOrientedEdge TreeN.zero,
      ¬ InL e S → omegaRealEdgeDrop A.potential e = 𝟘

theorem omegaRealEnergyOn_le_support
    (W : OmegaNode TreeN.zero → TreeR QStar)
    (S F : List (OmegaOrientedEdge TreeN.zero))
    (hS : NodupL S) (hF : NodupL F)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      ¬ InL e S → omegaRealEdgeDrop W e = 𝟘) :
    omegaRealEnergyOn W F ≤ omegaRealEnergyOn W S := by
  unfold omegaRealEnergyOn
  exact SComplex.sumRL_le_carrier hF hS
    (fun e _ he =>
      (omegaRealEdgeCost_eq_zero_iff_drop_eq_zero W e).mpr (h e he))
    (fun e _ => omegaRealEdgeCost_nonneg W e)

theorem omegaPinnedRealUniformGradientSupport_limit
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (S : List (OmegaOrientedEdge TreeN.zero))
    (hSupport : ∀ n : TreeN, ∀ e : OmegaOrientedEdge TreeN.zero,
      ¬ InL e S → omegaRealEdgeDrop (V n).potential e = 𝟘)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e S) :
    omegaRealEdgeDrop L.potential e = 𝟘 := by
  have hZero : TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) 𝟘 := by
    have hSeq :
        (fun n : TreeN => omegaRealEdgeDrop (V n).potential e) =
          (fun _ : TreeN => (𝟘 : TreeR QStar)) := by
      funext n
      exact hSupport n e he
    rw [hSeq]
    exact omegaRealConverges_constant 𝟘
  exact TreeR.limit_unique (hEdge e) hZero

theorem omegaPinnedRealUniformGradientSupport_difference
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (S : List (OmegaOrientedEdge TreeN.zero))
    (hSupport : ∀ n : TreeN, ∀ e : OmegaOrientedEdge TreeN.zero,
      ¬ InL e S → omegaRealEdgeDrop (V n).potential e = 𝟘)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e S) :
    omegaRealEdgeDrop
      (fun v => L.potential v + -(V n).potential v) e = 𝟘 := by
  rw [omegaRealEdgeDrop_sub,
    omegaPinnedRealUniformGradientSupport_limit V L S hSupport hEdge e he,
    hSupport n e he, neg_zero, add_zero]

theorem omegaPinnedRealUniformGradientSupport_fixedCore
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (S : List (OmegaOrientedEdge TreeN.zero))
    (hSupport : ∀ n : TreeN, ∀ e : OmegaOrientedEdge TreeN.zero,
      ¬ InL e S → omegaRealEdgeDrop (V n).potential e = 𝟘)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L) :
    OmegaPinnedRealFixedCoreDominates V L := by
  let H : List (OmegaOrientedEdge TreeN.zero) := FTree.dedupL S
  have hH : NodupL H := FTree.nodup_dedupL S
  refine ⟨H, hH, ?_⟩
  intro n F hF
  apply omegaRealEnergyOn_le_support
    (fun v => L.potential v + -(V n).potential v) H F hH hF
  intro e he
  apply omegaPinnedRealUniformGradientSupport_difference V L S
    hSupport hEdge n e
  intro hes
  exact he ((FTree.mem_dedupL S e).mpr hes)

theorem omegaPinnedRealUniformFiniteGradient_limit_finiteGradient
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L) :
    OmegaPinnedRealFiniteGradient L := by
  obtain ⟨S, hS⟩ := hSupport
  refine ⟨S, ?_⟩
  intro e he
  exact omegaPinnedRealUniformGradientSupport_limit V L S hS hEdge e he

theorem omegaPinnedRealUniformFiniteGradient_fixedCore
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L) :
    OmegaPinnedRealFixedCoreDominates V L := by
  obtain ⟨S, hS⟩ := hSupport
  exact omegaPinnedRealUniformGradientSupport_fixedCore V L S hS hEdge

theorem omegaPinnedRealUniformFiniteGradient_uniformCore
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L) :
    OmegaPinnedRealUniformCoreDominates V L :=
  omegaPinnedRealFixedCore_uniformCore V L
    (omegaPinnedRealUniformFiniteGradient_fixedCore V L hSupport hEdge)

theorem omegaPinnedRealUniformFiniteGradient_edgewise_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L) :
    OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealFixedCore_edgewise_strong V L hEdge
    (omegaPinnedRealUniformFiniteGradient_fixedCore V L hSupport hEdge)

theorem omegaPinnedRealUniformFiniteGradient_finiteEnergy_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (hFinite : OmegaPinnedRealFiniteEdgeEnergyConverges V L) :
    OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealUniformFiniteGradient_edgewise_strong V L hSupport
    (omegaPinnedRealFiniteEdgeEnergyConverges_edgewise V L hFinite)

theorem omegaPinnedRealUniformFiniteGradient_strong_iff_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V) :
    OmegaPinnedRealStrongConverges V L ↔
      OmegaPinnedRealEdgewiseConverges V L := by
  constructor
  · exact omegaPinnedRealStrongConverges_edgewise V L
  · exact omegaPinnedRealUniformFiniteGradient_edgewise_strong V L hSupport

theorem omegaPinnedRealUniformFiniteGradient_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealUniformFiniteGradient
      (fun n => omegaPinnedRealRebase (V n) b) := by
  obtain ⟨S, hS⟩ := hSupport
  refine ⟨S, ?_⟩
  intro n e he
  rw [omegaPinnedRealRebase_edgeDrop]
  exact hS n e he

end Rootless
end LocalStar
