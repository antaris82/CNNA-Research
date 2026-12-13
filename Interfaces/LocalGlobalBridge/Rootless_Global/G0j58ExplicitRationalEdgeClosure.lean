import Rootless_Global.G0j57FiniteSupportScalarClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

structure OmegaPinnedRealPointwiseEdgeRationalApprox
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor) where
  rational : OmegaOrientedEdge TreeN.zero → TreeN → QStar
  close : ∀ (e : OmegaOrientedEdge TreeN.zero) (n : TreeN),
    TreeR.RClose (omegaRealEdgeDrop (V n).potential e)
      (TreeR.ofQ (rational e n)) (eps (K := QStar) n)

def omegaPinnedRealPointwiseEdgeApproxData
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (D : OmegaPinnedRealPointwiseEdgeRationalApprox V) :
    OmegaPinnedRealEdgeApproxData V where
  rational := D.rational
  schedule := fun _ k => k
  approximates := by
    intro e
    exact TreeR.approxData_of_pointwise (fun n => D.close e n)

theorem omegaPinnedRealEnergyCauchy_gradientExists_of_pointwiseRational
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealPointwiseEdgeRationalApprox V) :
    OmegaPinnedRealEdgewiseGradientLimitExists V :=
  omegaPinnedRealEnergyCauchy_gradientLimit_of_approxData
    V μ hCauchy (omegaPinnedRealPointwiseEdgeApproxData V D)

theorem omegaPinnedRealEnergyCauchy_strongExists_of_pointwiseRational
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealPointwiseEdgeRationalApprox V) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L :=
  (omegaPinnedRealEnergyCauchy_strongExists_iff_gradientExists
    V μ hCauchy).mpr
      (omegaPinnedRealEnergyCauchy_gradientExists_of_pointwiseRational
        V μ hCauchy D)

theorem omegaPinnedRealEnergyCauchy_strongFiniteExists_of_pointwiseRational
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealPointwiseEdgeRationalApprox V)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L ∧ OmegaPinnedRealFiniteGradient L := by
  obtain ⟨L, hL⟩ :=
    omegaPinnedRealEnergyCauchy_strongExists_of_pointwiseRational
      V μ hCauchy D
  refine ⟨L, hL, ?_⟩
  exact omegaPinnedRealUniformFiniteGradient_limit_finiteGradient
    V L hSupport (omegaPinnedRealStrongConverges_edgewise V L hL)

structure OmegaPinnedRealExactRationalPotentialStages
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor) where
  rational : TreeN → OmegaNode TreeN.zero → QStar
  potential_eq : ∀ (n : TreeN) (v : OmegaNode TreeN.zero),
    (V n).potential v = TreeR.ofQ (rational n v)

def omegaPinnedRealExactRationalStages_pointwise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (D : OmegaPinnedRealExactRationalPotentialStages V) :
    OmegaPinnedRealPointwiseEdgeRationalApprox V where
  rational := fun e n => omegaEdgeDrop TreeN.zero (D.rational n) e
  close := by
    intro e n
    have hPot : (V n).potential =
        (fun v => TreeR.ofQ (D.rational n v)) := by
      funext v
      exact D.potential_eq n v
    change TreeR.RClose (omegaRealEdgeDrop (V n).potential e)
      (TreeR.ofQ (omegaEdgeDrop TreeN.zero (D.rational n) e))
      (eps (K := QStar) n)
    rw [hPot, omegaRealEdgeDrop_ofQ]
    exact TreeR.rclose_self _ _ (eps_nonneg (K := QStar) n)

theorem omegaPinnedRealEnergyCauchy_strongExists_of_exactRationalStages
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealExactRationalPotentialStages V) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealEnergyCauchy_strongExists_of_pointwiseRational
    V μ hCauchy (omegaPinnedRealExactRationalStages_pointwise V D)

def omegaPinnedRealPointwiseEdgeRationalApprox_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (D : OmegaPinnedRealPointwiseEdgeRationalApprox V)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealPointwiseEdgeRationalApprox
      (fun n => omegaPinnedRealRebase (V n) b) where
  rational := D.rational
  close := by
    intro e n
    change TreeR.RClose
      (omegaRealEdgeDrop (omegaPinnedRealRebase (V n) b).potential e)
      (TreeR.ofQ (D.rational e n)) (eps (K := QStar) n)
    rw [omegaPinnedRealRebase_edgeDrop]
    exact D.close e n

theorem omegaPinnedRealEnergyCauchy_strongExists_rebase_of_pointwiseRational
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealPointwiseEdgeRationalApprox V)
    (b : OmegaNode TreeN.zero) :
    ∃ L : OmegaPinnedRealEnergyCarrier b,
      OmegaPinnedRealStrongConverges
        (fun n => omegaPinnedRealRebase (V n) b) L :=
  omegaPinnedRealEnergyCauchy_strongExists_of_pointwiseRational
    (fun n => omegaPinnedRealRebase (V n) b) μ
    (omegaPinnedRealRebase_cauchy V μ hCauchy b)
    (omegaPinnedRealPointwiseEdgeRationalApprox_rebase V D b)


def omegaTrackedRationalStages_exactPotential
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealExactRationalPotentialStages
      (omegaTrackedRationalStage T anchor) where
  rational := fun n v => T.potential n v + -T.potential n anchor
  potential_eq := by
    intro n v
    change TreeR.ofQ (T.potential n v) +
      -TreeR.ofQ (T.potential n anchor) =
      TreeR.ofQ (T.potential n v + -T.potential n anchor)
    rw [TreeR.ofQ_add, TreeR.ofQ_neg]

def omegaTrackedRationalStages_pointwise
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealPointwiseEdgeRationalApprox
      (omegaTrackedRationalStage T anchor) :=
  omegaPinnedRealExactRationalStages_pointwise
    (omegaTrackedRationalStage T anchor)
    (omegaTrackedRationalStages_exactPotential T anchor)

end Rootless
end LocalStar
