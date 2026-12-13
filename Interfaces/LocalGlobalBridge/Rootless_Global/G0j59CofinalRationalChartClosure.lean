import Rootless_Global.G0j58ExplicitRationalEdgeClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

structure OmegaPinnedRealCofinalRationalEdgeCharts
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor) where
  chart : TreeN → List (OmegaOrientedEdge TreeN.zero)
  nodup : ∀ n : TreeN, NodupL (chart n)
  threshold : OmegaOrientedEdge TreeN.zero → TreeN
  rational : TreeN → OmegaOrientedEdge TreeN.zero → QStar
  coverage : ∀ (e : OmegaOrientedEdge TreeN.zero) (n : TreeN),
    TreeN.PathLE (threshold e) n → InL e (chart n)
  close_on_chart : ∀ (n : TreeN) (e : OmegaOrientedEdge TreeN.zero),
    InL e (chart n) →
      TreeR.RClose (omegaRealEdgeDrop (V n).potential e)
        (TreeR.ofQ (rational n e)) (eps (K := QStar) n)

def omegaPinnedRealCofinalRationalEdgeCharts_approxData
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (D : OmegaPinnedRealCofinalRationalEdgeCharts V) :
    OmegaPinnedRealEdgeApproxData V where
  rational := fun e n => D.rational n e
  schedule := fun e k => TreeN.maxN (D.threshold e) k
  approximates := by
    intro e k n hn
    have hThreshold : TreeN.PathLE (D.threshold e) n :=
      TreeN.le_of_maxN_le_left hn
    have hPrecision : TreeN.PathLE k n :=
      TreeN.le_of_maxN_le_right hn
    exact TreeR.rclose_mono
      (D.close_on_chart n e (D.coverage e n hThreshold))
      (eps_le_eps hPrecision)

theorem omegaPinnedRealEnergyCauchy_gradientExists_of_cofinalCharts
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealCofinalRationalEdgeCharts V) :
    OmegaPinnedRealEdgewiseGradientLimitExists V :=
  omegaPinnedRealEnergyCauchy_gradientLimit_of_approxData
    V μ hCauchy (omegaPinnedRealCofinalRationalEdgeCharts_approxData V D)

theorem omegaPinnedRealEnergyCauchy_strongExists_of_cofinalCharts
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealCofinalRationalEdgeCharts V) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L :=
  (omegaPinnedRealEnergyCauchy_strongExists_iff_gradientExists
    V μ hCauchy).mpr
      (omegaPinnedRealEnergyCauchy_gradientExists_of_cofinalCharts
        V μ hCauchy D)

theorem omegaPinnedRealEnergyCauchy_strongFiniteExists_of_cofinalCharts
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealCofinalRationalEdgeCharts V)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L ∧ OmegaPinnedRealFiniteGradient L := by
  obtain ⟨L, hL⟩ :=
    omegaPinnedRealEnergyCauchy_strongExists_of_cofinalCharts V μ hCauchy D
  exact ⟨L, hL,
    omegaPinnedRealUniformFiniteGradient_limit_finiteGradient
      V L hSupport (omegaPinnedRealStrongConverges_edgewise V L hL)⟩

def omegaPinnedRealCofinalRationalEdgeCharts_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (D : OmegaPinnedRealCofinalRationalEdgeCharts V)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealCofinalRationalEdgeCharts
      (fun n => omegaPinnedRealRebase (V n) b) where
  chart := D.chart
  nodup := D.nodup
  threshold := D.threshold
  rational := D.rational
  coverage := D.coverage
  close_on_chart := by
    intro n e he
    change TreeR.RClose
      (omegaRealEdgeDrop (omegaPinnedRealRebase (V n) b).potential e)
      (TreeR.ofQ (D.rational n e)) (eps (K := QStar) n)
    rw [omegaPinnedRealRebase_edgeDrop]
    exact D.close_on_chart n e he

theorem omegaPinnedRealEnergyCauchy_strongExists_rebase_of_cofinalCharts
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealCofinalRationalEdgeCharts V)
    (b : OmegaNode TreeN.zero) :
    ∃ L : OmegaPinnedRealEnergyCarrier b,
      OmegaPinnedRealStrongConverges
        (fun n => omegaPinnedRealRebase (V n) b) L :=
  omegaPinnedRealEnergyCauchy_strongExists_of_cofinalCharts
    (fun n => omegaPinnedRealRebase (V n) b) μ
    (omegaPinnedRealRebase_cauchy V μ hCauchy b)
    (omegaPinnedRealCofinalRationalEdgeCharts_rebase V D b)

structure OmegaPinnedRealCofinalExactRationalEdgeCharts
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor) where
  chart : TreeN → List (OmegaOrientedEdge TreeN.zero)
  nodup : ∀ n : TreeN, NodupL (chart n)
  threshold : OmegaOrientedEdge TreeN.zero → TreeN
  rational : TreeN → OmegaOrientedEdge TreeN.zero → QStar
  coverage : ∀ (e : OmegaOrientedEdge TreeN.zero) (n : TreeN),
    TreeN.PathLE (threshold e) n → InL e (chart n)
  exact_on_chart : ∀ (n : TreeN) (e : OmegaOrientedEdge TreeN.zero),
    InL e (chart n) →
      omegaRealEdgeDrop (V n).potential e = TreeR.ofQ (rational n e)

def omegaPinnedRealCofinalExactRationalEdgeCharts_asApprox
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (D : OmegaPinnedRealCofinalExactRationalEdgeCharts V) :
    OmegaPinnedRealCofinalRationalEdgeCharts V where
  chart := D.chart
  nodup := D.nodup
  threshold := D.threshold
  rational := D.rational
  coverage := D.coverage
  close_on_chart := by
    intro n e he
    rw [D.exact_on_chart n e he]
    exact TreeR.rclose_self _ _ (eps_nonneg (K := QStar) n)

theorem omegaPinnedRealEnergyCauchy_strongExists_of_cofinalExactEdges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealCofinalExactRationalEdgeCharts V) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealEnergyCauchy_strongExists_of_cofinalCharts
    V μ hCauchy (omegaPinnedRealCofinalExactRationalEdgeCharts_asApprox V D)

structure OmegaPinnedRealCofinalExactRationalPotentialCharts
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor) where
  chart : TreeN → List (OmegaOrientedEdge TreeN.zero)
  nodup : ∀ n : TreeN, NodupL (chart n)
  threshold : OmegaOrientedEdge TreeN.zero → TreeN
  rationalPotential : TreeN → OmegaNode TreeN.zero → QStar
  coverage : ∀ (e : OmegaOrientedEdge TreeN.zero) (n : TreeN),
    TreeN.PathLE (threshold e) n → InL e (chart n)
  exact_on_chart : ∀ (n : TreeN) (e : OmegaOrientedEdge TreeN.zero),
    InL e (chart n) →
      omegaRealEdgeDrop (V n).potential e =
        TreeR.ofQ (omegaEdgeDrop TreeN.zero (rationalPotential n) e)

def omegaPinnedRealCofinalExactRationalPotentialCharts_asEdge
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (D : OmegaPinnedRealCofinalExactRationalPotentialCharts V) :
    OmegaPinnedRealCofinalExactRationalEdgeCharts V where
  chart := D.chart
  nodup := D.nodup
  threshold := D.threshold
  rational := fun n e => omegaEdgeDrop TreeN.zero (D.rationalPotential n) e
  coverage := D.coverage
  exact_on_chart := D.exact_on_chart

theorem omegaPinnedRealEnergyCauchy_strongExists_of_cofinalExactPotentials
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (D : OmegaPinnedRealCofinalExactRationalPotentialCharts V) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealEnergyCauchy_strongExists_of_cofinalExactEdges
    V μ hCauchy (omegaPinnedRealCofinalExactRationalPotentialCharts_asEdge V D)

theorem omegaPinnedRealCofinalRationalEdgeCharts_limit_independent
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ ν : TreeN → TreeN)
    (hμ : OmegaPinnedRealEnergyCauchy V μ)
    (hν : OmegaPinnedRealEnergyCauchy V ν)
    (D E : OmegaPinnedRealCofinalRationalEdgeCharts V) :
    omegaPinnedRealCauchyLimitCarrier V μ hμ
        (omegaPinnedRealCofinalRationalEdgeCharts_approxData V D) =
      omegaPinnedRealCauchyLimitCarrier V ν hν
        (omegaPinnedRealCofinalRationalEdgeCharts_approxData V E) :=
  omegaPinnedRealCauchyLimitCarrier_unique V μ ν hμ hν
    (omegaPinnedRealCofinalRationalEdgeCharts_approxData V D)
    (omegaPinnedRealCofinalRationalEdgeCharts_approxData V E)

end Rootless
end LocalStar
