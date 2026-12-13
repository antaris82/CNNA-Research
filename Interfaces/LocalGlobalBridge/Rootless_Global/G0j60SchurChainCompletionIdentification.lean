import Rootless_Global.G0j59CofinalRationalChartClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaEnergyOn_difference_reverse
    (U V : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (fun v => U v + -V v) F =
      omegaEnergyOn TreeN.zero (fun v => V v + -U v) F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      have hDrop :
          omegaEdgeDrop TreeN.zero (fun v => U v + -V v) e =
            -omegaEdgeDrop TreeN.zero (fun v => V v + -U v) e := by
        rw [omegaEdgeDrop_sub_potentials, omegaEdgeDrop_sub_potentials]
        exact (neg_sub_eq (omegaEdgeDrop TreeN.zero V e)
          (omegaEdgeDrop TreeN.zero U e)).symm
      have hCost :
          omegaEdgeCost TreeN.zero (fun v => U v + -V v) e =
            omegaEdgeCost TreeN.zero (fun v => V v + -U v) e := by
        unfold omegaEdgeCost
        rw [hDrop, neg_mul_neg]
      change omegaEdgeCost TreeN.zero (fun v => U v + -V v) e +
          omegaEnergyOn TreeN.zero (fun v => U v + -V v) es =
        omegaEdgeCost TreeN.zero (fun v => V v + -U v) e +
          omegaEnergyOn TreeN.zero (fun v => V v + -U v) es
      rw [hCost, ih]

theorem omegaChain_primitiveTailMod_generalEnergyCauchy
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) :
    OmegaGeneralEnergyCauchy C.potential μ := by
  intro k n m hn hm F hF
  cases TreeN.le_or_lt n m with
  | inl hnm =>
      rw [omegaEnergyOn_difference_reverse (C.potential n) (C.potential m) F]
      exact omegaChain_finiteEdgeEnergy_tail C μ hμ F hF k n m hn hnm
  | inr hmn =>
      exact omegaChain_finiteEdgeEnergy_tail C μ hμ F hF k m n hm
        (TreeN.le_of_lt hmn)

theorem omegaChain_stage_boundedEnergy
    (C : OmegaFreeTerminalChain) (n : TreeN) :
    omegaBoundedEnergy TreeN.zero (C.potential n) :=
  ⟨C.energy n, (C.optimal n).2.1⟩

def omegaChainTrackedRationalData
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) :
    OmegaTrackedRationalEnergyData where
  potential := C.potential
  modulus := μ
  cauchy := omegaChain_primitiveTailMod_generalEnergyCauchy C μ hμ
  bounded := omegaChain_stage_boundedEnergy C

def omegaChainTrackedRationalData_of_scalarMod
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hE : TOField.IsModulus C.energy μ) :
    OmegaTrackedRationalEnergyData :=
  omegaChainTrackedRationalData C μ
    ((omegaChain_energyCauchy_iff_isModulus C μ).mpr hE)

theorem omegaChain_trackedLimit_eq_pathIntegral
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) :
    (omegaTrackedRationalLimit
        (omegaChainTrackedRationalData C μ hμ) anchor).potential v =
      omegaChainLimitPotential C μ hμ anchor v := by
  change omegaGeneralLimitPotential C.potential μ
      (omegaChain_primitiveTailMod_generalEnergyCauchy C μ hμ) anchor v =
    omegaChainLimitPotential C μ hμ anchor v
  exact TreeR.limit_unique
    (omegaGeneralLimitPotential_converges C.potential μ
      (omegaChain_primitiveTailMod_generalEnergyCauchy C μ hμ) anchor v)
    (omegaChainLimitPotential_converges C μ hμ anchor v)

theorem omegaChain_trackedLimit_potential_ext
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero) :
    (omegaTrackedRationalLimit
      (omegaChainTrackedRationalData C μ hμ) anchor).potential =
        omegaChainLimitPotential C μ hμ anchor := by
  funext v
  exact omegaChain_trackedLimit_eq_pathIntegral C μ hμ anchor v

def omegaChainGenericCauchyLimit
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealEnergyCarrier anchor :=
  let T := omegaChainTrackedRationalData C μ hμ
  omegaPinnedRealCauchyLimitCarrier (omegaTrackedRationalStage T anchor) μ
    (omegaTrackedRationalStages_cauchy T anchor)
    (omegaPinnedRealPointwiseEdgeApproxData
      (omegaTrackedRationalStage T anchor)
      (omegaTrackedRationalStages_pointwise T anchor))

theorem omegaChain_genericLimit_eq_trackedLimit
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero) :
    omegaChainGenericCauchyLimit C μ hμ anchor =
      omegaTrackedRationalLimit (omegaChainTrackedRationalData C μ hμ) anchor := by
  let T := omegaChainTrackedRationalData C μ hμ
  apply omegaPinnedRealStrongLimit_unique (omegaTrackedRationalStage T anchor)
  · exact omegaPinnedRealCauchyLimitCarrier_strong
      (omegaTrackedRationalStage T anchor) μ
      (omegaTrackedRationalStages_cauchy T anchor)
      (omegaPinnedRealPointwiseEdgeApproxData
        (omegaTrackedRationalStage T anchor)
        (omegaTrackedRationalStages_pointwise T anchor))
  · exact omegaTrackedRationalLimit_strongConverges T anchor

theorem omegaChain_genericLimit_eq_pathIntegral
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) :
    (omegaChainGenericCauchyLimit C μ hμ anchor).potential v =
      omegaChainLimitPotential C μ hμ anchor v := by
  rw [omegaChain_genericLimit_eq_trackedLimit C μ hμ anchor]
  exact omegaChain_trackedLimit_eq_pathIntegral C μ hμ anchor v

end Rootless
end LocalStar
