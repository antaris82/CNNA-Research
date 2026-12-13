import Rootless_Global.G0j49FiniteEdgeEnergyConvergence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaPinnedRealUniformCoreDominates
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor) : Prop :=
  ∀ k : TreeN, ∃ H : List (OmegaOrientedEdge TreeN.zero),
    NodupL H ∧
      ∀ n : TreeN, ∀ F : List (OmegaOrientedEdge TreeN.zero),
        NodupL F →
          omegaRealEnergyOn
            (fun v => L.potential v + -(V n).potential v) F ≤
          omegaRealEnergyOn
            (fun v => L.potential v + -(V n).potential v) H +
            TreeR.ofQ (eps (K := QStar) k)

theorem omegaRealDoubleEps_succ (k : TreeN) :
    TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) +
      TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) =
      TreeR.ofQ (eps (K := QStar) k) := by
  rw [← TreeR.ofQ_add, eps_succ_add]

theorem omegaPinnedRealFiniteEnergy_uniformCore_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hFinite : OmegaPinnedRealFiniteEdgeEnergyConverges V L)
    (hCore : OmegaPinnedRealUniformCoreDominates V L) :
    OmegaPinnedRealStrongConverges V L := by
  intro k
  obtain ⟨H, _, hDom⟩ := hCore (TreeN.succ k)
  obtain ⟨N, hN⟩ := hFinite H (TreeN.succ k)
  refine ⟨N, ?_⟩
  intro n hn F hF
  have hSmall := (hN n hn).1
  rw [zero_add] at hSmall
  have hBound := TreeR.le_trans (hDom n F hF)
    (TreeR.add_le_add_right
      (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) hSmall)
  rw [omegaRealDoubleEps_succ k] at hBound
  exact hBound

theorem omegaPinnedRealEdgewise_uniformCore_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L)
    (hCore : OmegaPinnedRealUniformCoreDominates V L) :
    OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealFiniteEnergy_uniformCore_strong V L
    (omegaPinnedRealEdgewiseConverges_finiteEnergy V L hEdge) hCore

theorem omegaPinnedRealUniformCore_strong_iff_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hCore : OmegaPinnedRealUniformCoreDominates V L) :
    OmegaPinnedRealStrongConverges V L ↔
      OmegaPinnedRealEdgewiseConverges V L := by
  constructor
  · exact omegaPinnedRealStrongConverges_edgewise V L
  · intro hEdge
    exact omegaPinnedRealEdgewise_uniformCore_strong V L hEdge hCore

theorem omegaPinnedRealUniformCore_strong_iff_finiteEnergy
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hCore : OmegaPinnedRealUniformCoreDominates V L) :
    OmegaPinnedRealStrongConverges V L ↔
      OmegaPinnedRealFiniteEdgeEnergyConverges V L := by
  constructor
  · exact omegaPinnedRealStrongConverges_finiteEnergy V L
  · intro hFinite
    exact omegaPinnedRealFiniteEnergy_uniformCore_strong V L hFinite hCore

theorem omegaPinnedRealUniformCore_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (L : OmegaPinnedRealEnergyCarrier a)
    (hCore : OmegaPinnedRealUniformCoreDominates V L)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealUniformCoreDominates
      (fun n => omegaPinnedRealRebase (V n) b)
      (omegaPinnedRealRebase L b) := by
  intro k
  obtain ⟨H, hH, hDom⟩ := hCore k
  refine ⟨H, hH, ?_⟩
  intro n F hF
  have hf := omegaPinnedRealRebase_difference_energyOn L (V n) b F
  have hh := omegaPinnedRealRebase_difference_energyOn L (V n) b H
  change omegaRealEnergyOn
      (fun v => (omegaPinnedRealRebase L b).potential v +
        -(omegaPinnedRealRebase (V n) b).potential v) F ≤
    omegaRealEnergyOn
      (fun v => (omegaPinnedRealRebase L b).potential v +
        -(omegaPinnedRealRebase (V n) b).potential v) H +
      TreeR.ofQ (eps (K := QStar) k)
  rw [hf, hh]
  exact hDom n F hF

def OmegaPinnedRealFixedCoreDominates
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor) : Prop :=
  ∃ H : List (OmegaOrientedEdge TreeN.zero),
    NodupL H ∧
      ∀ n : TreeN, ∀ F : List (OmegaOrientedEdge TreeN.zero),
        NodupL F →
          omegaRealEnergyOn
            (fun v => L.potential v + -(V n).potential v) F ≤
          omegaRealEnergyOn
            (fun v => L.potential v + -(V n).potential v) H

theorem omegaPinnedRealFixedCore_uniformCore
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hFixed : OmegaPinnedRealFixedCoreDominates V L) :
    OmegaPinnedRealUniformCoreDominates V L := by
  obtain ⟨H, hH, hDom⟩ := hFixed
  intro k
  refine ⟨H, hH, ?_⟩
  intro n F hF
  have hEps : (𝟘 : TreeR QStar) ≤
      TreeR.ofQ (eps (K := QStar) k) :=
    TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k)
  have hPlus := TreeR.add_le_add_left
    (omegaRealEnergyOn
      (fun v => L.potential v + -(V n).potential v) H) hEps
  rw [add_zero] at hPlus
  exact TreeR.le_trans (hDom n F hF) hPlus

theorem omegaPinnedRealFixedCore_edgewise_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L)
    (hFixed : OmegaPinnedRealFixedCoreDominates V L) :
    OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealEdgewise_uniformCore_strong V L hEdge
    (omegaPinnedRealFixedCore_uniformCore V L hFixed)

theorem omegaPinnedRealFixedCore_finiteEnergy_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hFinite : OmegaPinnedRealFiniteEdgeEnergyConverges V L)
    (hFixed : OmegaPinnedRealFixedCoreDominates V L) :
    OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealFiniteEnergy_uniformCore_strong V L hFinite
    (omegaPinnedRealFixedCore_uniformCore V L hFixed)

end Rootless
end LocalStar
