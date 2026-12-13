import Rootless_Global.G0j55PathIntegratedRealEnergyClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaPinnedRealGradientWalkIntegral
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) : TreeR QStar :=
  match p with
  | .refl _ => 𝟘
  | .forward w c => g (w, c)
  | .reverse q => -(omegaPinnedRealGradientWalkIntegral g q)
  | .trans q r =>
      omegaPinnedRealGradientWalkIntegral g q +
        omegaPinnedRealGradientWalkIntegral g r

theorem omegaPinnedRealGradientWalkIntegral_converges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e))
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) :
    TreeR.ConvergesTo
      (fun n => (V n).potential u + -(V n).potential v)
      (omegaPinnedRealGradientWalkIntegral g p) := by
  induction p with
  | refl w =>
      have hf : (fun n => (V n).potential w + -(V n).potential w) =
          (fun _ : TreeN => (𝟘 : TreeR QStar)) := by
        funext n
        exact CRing.add_neg_cancel _
      rw [hf]
      change TreeR.ConvergesTo (fun _ : TreeN => (𝟘 : TreeR QStar)) 𝟘
      exact omegaRealConverges_constant 𝟘
  | forward w c =>
      change TreeR.ConvergesTo
        (fun n => omegaRealEdgeDrop (V n).potential (w, c)) (g (w, c))
      exact hg (w, c)
  | reverse q ih =>
      exact omegaRealConverges_difference_reverse ih
  | trans q r ih₁ ih₂ =>
      exact omegaRealConverges_difference_trans ih₁ ih₂

theorem omegaPinnedRealGradientWalkIntegral_path_independent
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e))
    {u v : OmegaNode TreeN.zero}
    (p q : OmegaDataWalk TreeN.zero u v) :
    omegaPinnedRealGradientWalkIntegral g p =
      omegaPinnedRealGradientWalkIntegral g q :=
  TreeR.limit_unique
    (omegaPinnedRealGradientWalkIntegral_converges V g hg p)
    (omegaPinnedRealGradientWalkIntegral_converges V g hg q)

def omegaPinnedRealGradientLimitPotential
    (anchor : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (v : OmegaNode TreeN.zero) : TreeR QStar :=
  omegaPinnedRealGradientWalkIntegral g (omegaCanonicalDataWalk v anchor)

theorem omegaPinnedRealGradientLimitPotential_converges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e))
    (v : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => (V n).potential v)
      (omegaPinnedRealGradientLimitPotential anchor g v) := by
  have hw := omegaPinnedRealGradientWalkIntegral_converges
    V g hg (omegaCanonicalDataWalk v anchor)
  have hf : (fun n => (V n).potential v + -(V n).potential anchor) =
      (fun n => (V n).potential v) := by
    funext n
    rw [(V n).gauge, neg_zero, add_zero]
  rw [hf] at hw
  exact hw

theorem omegaPinnedRealGradientLimitPotential_gauge
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e)) :
    omegaPinnedRealGradientLimitPotential anchor g anchor = 𝟘 := by
  have h := omegaPinnedRealGradientLimitPotential_converges V g hg anchor
  have hf : (fun n => (V n).potential anchor) =
      (fun _ : TreeN => (𝟘 : TreeR QStar)) := by
    funext n
    exact (V n).gauge
  rw [hf] at h
  exact (TreeR.limit_unique (omegaRealConverges_constant 𝟘) h).symm

theorem omegaPinnedRealGradientLimitPotential_edge
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e))
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaPinnedRealGradientLimitPotential anchor g) e =
      g e := by
  have h₁ := omegaPinnedRealGradientLimitPotential_converges V g hg e.1
  have h₂ := omegaPinnedRealGradientLimitPotential_converges
    V g hg (omegaStep TreeN.zero e.1 e.2)
  have hs := TreeR.converges_add h₁ (TreeR.converges_neg h₂)
  change TreeR.ConvergesTo
    (fun n => omegaRealEdgeDrop (V n).potential e)
    (omegaRealEdgeDrop (omegaPinnedRealGradientLimitPotential anchor g) e) at hs
  exact TreeR.limit_unique hs (hg e)

theorem omegaPinnedRealGradientLimitPotential_energyOn_converges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e))
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun n => omegaRealEnergyOn (V n).potential F)
      (omegaRealEnergyOn (omegaPinnedRealGradientLimitPotential anchor g) F) := by
  induction F with
  | nil =>
      change TreeR.ConvergesTo
        (fun _ : TreeN => (𝟘 : TreeR QStar)) 𝟘
      exact omegaRealConverges_constant 𝟘
  | cons e es ih =>
      have hp := TreeR.converges_mul (hg e) (hg e)
      have hDrop := omegaPinnedRealGradientLimitPotential_edge V g hg e
      have hcost : TreeR.ConvergesTo
          (fun n => omegaRealEdgeCost (V n).potential e)
          (omegaRealEdgeCost (omegaPinnedRealGradientLimitPotential anchor g) e) := by
        change TreeR.ConvergesTo
          (fun n => omegaRealEdgeDrop (V n).potential e *
            omegaRealEdgeDrop (V n).potential e)
          (omegaRealEdgeDrop (omegaPinnedRealGradientLimitPotential anchor g) e *
            omegaRealEdgeDrop (omegaPinnedRealGradientLimitPotential anchor g) e)
        rw [hDrop]
        exact hp
      have hs := TreeR.converges_add hcost ih
      change TreeR.ConvergesTo
        (fun n => omegaRealEdgeCost (V n).potential e +
          omegaRealEnergyOn (V n).potential es)
        (omegaRealEdgeCost (omegaPinnedRealGradientLimitPotential anchor g) e +
          omegaRealEnergyOn (omegaPinnedRealGradientLimitPotential anchor g) es)
      exact hs

theorem omegaPinnedRealGradientLimitPotential_boundedEnergy
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e)) :
    OmegaRealBoundedEnergy (omegaPinnedRealGradientLimitPotential anchor g) := by
  obtain ⟨B, hB⟩ := (V (μ TreeN.zero)).finiteEnergy
  refine ⟨omegaRealTwo * TreeR.ofQ (eps (K := QStar) TreeN.zero) +
    omegaRealTwo * B, ?_⟩
  intro F hF
  apply omegaConverges_le_of_eventual_bound
    (fun n => omegaRealEnergyOn (V n).potential F)
    (omegaRealEnergyOn (omegaPinnedRealGradientLimitPotential anchor g) F)
    (omegaRealTwo * TreeR.ofQ (eps (K := QStar) TreeN.zero) +
      omegaRealTwo * B)
    (omegaPinnedRealGradientLimitPotential_energyOn_converges V g hg F)
    (μ TreeN.zero)
  intro m hm
  exact omegaPinnedRealEnergyCauchy_stage_uniform_bound
    V μ hCauchy B hB m hm F hF

def omegaPinnedRealGradientLimitCarrier
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e)) :
    OmegaPinnedRealEnergyCarrier anchor where
  potential := omegaPinnedRealGradientLimitPotential anchor g
  gauge := omegaPinnedRealGradientLimitPotential_gauge V g hg
  finiteEnergy := omegaPinnedRealGradientLimitPotential_boundedEnergy V μ hCauchy g hg

theorem omegaPinnedRealGradientLimitCarrier_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e)) :
    OmegaPinnedRealEdgewiseConverges V
      (omegaPinnedRealGradientLimitCarrier V μ hCauchy g hg) := by
  intro e
  change TreeR.ConvergesTo
    (fun n => omegaRealEdgeDrop (V n).potential e)
    (omegaRealEdgeDrop (omegaPinnedRealGradientLimitPotential anchor g) e)
  rw [omegaPinnedRealGradientLimitPotential_edge V g hg e]
  exact hg e

theorem omegaPinnedRealGradientLimitCarrier_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e)) :
    OmegaPinnedRealStrongConverges V
      (omegaPinnedRealGradientLimitCarrier V μ hCauchy g hg) :=
  omegaPinnedRealEnergyCauchy_edgewise_strong V μ hCauchy
    (omegaPinnedRealGradientLimitCarrier V μ hCauchy g hg)
    (omegaPinnedRealGradientLimitCarrier_edgewise V μ hCauchy g hg)

theorem omegaPinnedRealEnergyCauchy_strongExists_iff_gradientExists
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ) :
    (∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L) ↔
      OmegaPinnedRealEdgewiseGradientLimitExists V := by
  constructor
  · intro hExists
    obtain ⟨L, hL⟩ := hExists
    refine ⟨fun e => omegaRealEdgeDrop L.potential e, ?_⟩
    exact omegaPinnedRealStrongConverges_edgewise V L hL
  · intro hExists
    obtain ⟨g, hg⟩ := hExists
    exact ⟨omegaPinnedRealGradientLimitCarrier V μ hCauchy g hg,
      omegaPinnedRealGradientLimitCarrier_strong V μ hCauchy g hg⟩

theorem omegaPinnedRealGradientLimitCarrier_unique
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ ν : TreeN → TreeN)
    (hμ : OmegaPinnedRealEnergyCauchy V μ)
    (hν : OmegaPinnedRealEnergyCauchy V ν)
    (g g' : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hg : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g e))
    (hg' : ∀ e, TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) (g' e)) :
    omegaPinnedRealGradientLimitCarrier V μ hμ g hg =
      omegaPinnedRealGradientLimitCarrier V ν hν g' hg' :=
  omegaPinnedRealStrongLimit_unique V _ _
    (omegaPinnedRealGradientLimitCarrier_strong V μ hμ g hg)
    (omegaPinnedRealGradientLimitCarrier_strong V ν hν g' hg')

theorem omegaPinnedRealCauchyLimitCarrier_eq_gradientLimitCarrier
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hμ : OmegaPinnedRealEnergyCauchy V μ)
    (A : OmegaPinnedRealEdgeApproxData V) :
    omegaPinnedRealCauchyLimitCarrier V μ hμ A =
      omegaPinnedRealGradientLimitCarrier V μ hμ
        (omegaPinnedRealCauchyLimitGradient V μ hμ A)
        (omegaPinnedRealCauchyLimitGradient_converges V μ hμ A) :=
  omegaPinnedRealStrongLimit_unique V _ _
    (omegaPinnedRealCauchyLimitCarrier_strong V μ hμ A)
    (omegaPinnedRealGradientLimitCarrier_strong V μ hμ
      (omegaPinnedRealCauchyLimitGradient V μ hμ A)
      (omegaPinnedRealCauchyLimitGradient_converges V μ hμ A))

end Rootless
end LocalStar
