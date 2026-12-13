import Rootless_Global.G0j52UniformEnergyEnvelope

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaPinnedRealEdgewiseConverges_stageDifferenceDrop
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun m => omegaRealEdgeDrop
        (fun v => (V m).potential v + -(V n).potential v) e)
      (omegaRealEdgeDrop
        (fun v => L.potential v + -(V n).potential v) e) := by
  have hConst : TreeR.ConvergesTo
      (fun _ : TreeN => -omegaRealEdgeDrop (V n).potential e)
      (-omegaRealEdgeDrop (V n).potential e) :=
    omegaRealConverges_constant _
  have hAdd := TreeR.converges_add (hEdge e) hConst
  have hFun :
      (fun m => omegaRealEdgeDrop
        (fun v => (V m).potential v + -(V n).potential v) e) =
      (fun m => omegaRealEdgeDrop (V m).potential e +
        -omegaRealEdgeDrop (V n).potential e) := by
    funext m
    exact omegaRealEdgeDrop_sub (V m).potential (V n).potential e
  rw [hFun, omegaRealEdgeDrop_sub]
  exact hAdd

theorem omegaPinnedRealEdgewiseConverges_stageDifferenceCost
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun m => omegaRealEdgeCost
        (fun v => (V m).potential v + -(V n).potential v) e)
      (omegaRealEdgeCost
        (fun v => L.potential v + -(V n).potential v) e) := by
  have hDrop := omegaPinnedRealEdgewiseConverges_stageDifferenceDrop
    V L hEdge n e
  have hProd := TreeR.converges_mul hDrop hDrop
  change TreeR.ConvergesTo
    (fun m => omegaRealEdgeDrop
      (fun v => (V m).potential v + -(V n).potential v) e *
      omegaRealEdgeDrop
        (fun v => (V m).potential v + -(V n).potential v) e)
    (omegaRealEdgeDrop
      (fun v => L.potential v + -(V n).potential v) e *
      omegaRealEdgeDrop
        (fun v => L.potential v + -(V n).potential v) e)
  exact hProd

theorem omegaPinnedRealEdgewiseConverges_stageDifferenceEnergyOn
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L)
    (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun m => omegaRealEnergyOn
        (fun v => (V m).potential v + -(V n).potential v) F)
      (omegaRealEnergyOn
        (fun v => L.potential v + -(V n).potential v) F) := by
  induction F with
  | nil =>
      change TreeR.ConvergesTo
        (fun _ : TreeN => (𝟘 : TreeR QStar)) 𝟘
      exact omegaRealConverges_constant 𝟘
  | cons e es ih =>
      have hSum := TreeR.converges_add
        (omegaPinnedRealEdgewiseConverges_stageDifferenceCost V L hEdge n e) ih
      change TreeR.ConvergesTo
        (fun m => omegaRealEdgeCost
          (fun v => (V m).potential v + -(V n).potential v) e +
          omegaRealEnergyOn
            (fun v => (V m).potential v + -(V n).potential v) es)
        (omegaRealEdgeCost
          (fun v => L.potential v + -(V n).potential v) e +
          omegaRealEnergyOn
            (fun v => L.potential v + -(V n).potential v) es)
      exact hSum

theorem omegaPinnedRealEnergyCauchy_edgewise_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L) :
    OmegaPinnedRealStrongConverges V L := by
  intro k
  refine ⟨μ k, ?_⟩
  intro n hn F hF
  apply omegaConverges_le_of_eventual_bound
    (fun m => omegaRealEnergyOn
      (fun v => (V m).potential v + -(V n).potential v) F)
    (omegaRealEnergyOn
      (fun v => L.potential v + -(V n).potential v) F)
    (TreeR.ofQ (eps (K := QStar) k))
    (omegaPinnedRealEdgewiseConverges_stageDifferenceEnergyOn V L hEdge n F)
    (μ k)
  intro m hm
  exact hCauchy k m n hm hn F hF

theorem omegaPinnedRealEnergyCauchy_finiteEnergy_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hFinite : OmegaPinnedRealFiniteEdgeEnergyConverges V L) :
    OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealEnergyCauchy_edgewise_strong V μ hCauchy L
    (omegaPinnedRealFiniteEdgeEnergyConverges_edgewise V L hFinite)

theorem omegaPinnedRealEnergyCauchy_strong_iff_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (L : OmegaPinnedRealEnergyCarrier anchor) :
    OmegaPinnedRealStrongConverges V L ↔
      OmegaPinnedRealEdgewiseConverges V L := by
  constructor
  · exact omegaPinnedRealStrongConverges_edgewise V L
  · exact omegaPinnedRealEnergyCauchy_edgewise_strong V μ hCauchy L

theorem omegaPinnedRealEnergyCauchy_strong_iff_finiteEnergy
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (L : OmegaPinnedRealEnergyCarrier anchor) :
    OmegaPinnedRealStrongConverges V L ↔
      OmegaPinnedRealFiniteEdgeEnergyConverges V L := by
  constructor
  · exact omegaPinnedRealStrongConverges_finiteEnergy V L
  · exact omegaPinnedRealEnergyCauchy_finiteEnergy_strong V μ hCauchy L

theorem omegaPinnedRealEnergyCauchy_edgewiseLimit_unique
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (A B : OmegaPinnedRealEnergyCarrier anchor)
    (hA : OmegaPinnedRealEdgewiseConverges V A)
    (hB : OmegaPinnedRealEdgewiseConverges V B) : A = B :=
  omegaPinnedRealStrongLimit_unique V A B
    (omegaPinnedRealEnergyCauchy_edgewise_strong V μ hCauchy A hA)
    (omegaPinnedRealEnergyCauchy_edgewise_strong V μ hCauchy B hB)

end Rootless
end LocalStar
