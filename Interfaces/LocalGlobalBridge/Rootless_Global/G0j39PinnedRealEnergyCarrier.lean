import Rootless_Global.G0j38GeneralEnergyLimitBounded

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaRealBoundedEnergy
    (V : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∃ M : TreeR QStar,
    ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaRealEnergyOn V F ≤ M

structure OmegaPinnedRealEnergyCarrier
    (anchor : OmegaNode TreeN.zero) where
  potential : OmegaNode TreeN.zero → TreeR QStar
  gauge : potential anchor = 𝟘
  finiteEnergy : OmegaRealBoundedEnergy potential

theorem omegaRealBoundedEnergy_bound_nonneg
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (M : TreeR QStar)
    (hM : ∀ F : List (OmegaOrientedEdge TreeN.zero),
      NodupL F → omegaRealEnergyOn V F ≤ M) :
    (𝟘 : TreeR QStar) ≤ M := by
  have h := hM [] (by trivial)
  change (𝟘 : TreeR QStar) ≤ M at h
  exact h

theorem omegaRealEdgeDrop_shift
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (a : TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (fun v => V v + a) e = omegaRealEdgeDrop V e := by
  change (V e.1 + a) + -(V (omegaStep TreeN.zero e.1 e.2) + a) =
    V e.1 + -V (omegaStep TreeN.zero e.1 e.2)
  exact CRing.add_sub_add_right _ _ _

theorem omegaRealEnergyOn_shift
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (a : TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (fun v => V v + a) F = omegaRealEnergyOn V F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaRealEdgeCost (fun v => V v + a) e +
        omegaRealEnergyOn (fun v => V v + a) es =
        omegaRealEdgeCost V e + omegaRealEnergyOn V es
      unfold omegaRealEdgeCost
      rw [omegaRealEdgeDrop_shift V a e, ih]

theorem omegaRealBoundedEnergy_shift
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (a : TreeR QStar) (hV : OmegaRealBoundedEnergy V) :
    OmegaRealBoundedEnergy (fun v => V v + a) := by
  obtain ⟨M, hM⟩ := hV
  exact ⟨M, fun F hF => by
    rw [omegaRealEnergyOn_shift V a F]
    exact hM F hF⟩

theorem omegaRealEdgeDrop_ofQ
    (U : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (fun v => TreeR.ofQ (U v)) e =
      TreeR.ofQ (omegaEdgeDrop TreeN.zero U e) := by
  change TreeR.ofQ (U e.1) +
      -TreeR.ofQ (U (omegaStep TreeN.zero e.1 e.2)) =
    TreeR.ofQ (U e.1 + -U (omegaStep TreeN.zero e.1 e.2))
  rw [TreeR.ofQ_add, TreeR.ofQ_neg]

theorem omegaRealEdgeCost_ofQ
    (U : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (fun v => TreeR.ofQ (U v)) e =
      TreeR.ofQ (omegaEdgeCost TreeN.zero U e) := by
  unfold omegaRealEdgeCost omegaEdgeCost
  rw [omegaRealEdgeDrop_ofQ U e]
  exact (TreeR.ofQ_mul _ _).symm

theorem omegaRealEnergyOn_ofQ
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (fun v => TreeR.ofQ (U v)) F =
      TreeR.ofQ (omegaEnergyOn TreeN.zero U F) := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaRealEdgeCost (fun v => TreeR.ofQ (U v)) e +
        omegaRealEnergyOn (fun v => TreeR.ofQ (U v)) es =
        TreeR.ofQ (omegaEdgeCost TreeN.zero U e +
          omegaEnergyOn TreeN.zero U es)
      rw [TreeR.ofQ_add, omegaRealEdgeCost_ofQ U e, ih]

theorem omegaRealBoundedEnergy_ofQ
    (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) :
    OmegaRealBoundedEnergy (fun v => TreeR.ofQ (U v)) := by
  obtain ⟨B, hB⟩ := hU
  refine ⟨TreeR.ofQ B, ?_⟩
  intro F hF
  rw [omegaRealEnergyOn_ofQ U F]
  exact TreeR.ofQ_le_ofQ (hB F hF)

def omegaPinnedRationalPotential
    (anchor : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) :
    OmegaPinnedRealEnergyCarrier anchor where
  potential := fun v => TreeR.ofQ (U v) + -TreeR.ofQ (U anchor)
  gauge := CRing.add_neg_cancel _
  finiteEnergy := omegaRealBoundedEnergy_shift
    (fun v => TreeR.ofQ (U v)) (-TreeR.ofQ (U anchor))
    (omegaRealBoundedEnergy_ofQ U hU)

def omegaGeneralLimitPinned
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (N : TreeN) (hN : TreeN.PathLE (μ TreeN.zero) N)
    (hU : omegaBoundedEnergy TreeN.zero (U N))
    (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealEnergyCarrier anchor where
  potential := omegaGeneralLimitPotential U μ hμ anchor
  gauge := omegaGeneralLimitPotential_gauge U μ hμ anchor
  finiteEnergy := omegaGeneralLimitPotential_boundedEnergy U μ hμ N hN hU anchor

theorem omegaGeneralLimitPinned_potential
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (N : TreeN) (hN : TreeN.PathLE (μ TreeN.zero) N)
    (hU : omegaBoundedEnergy TreeN.zero (U N))
    (anchor v : OmegaNode TreeN.zero) :
    (omegaGeneralLimitPinned U μ hμ N hN hU anchor).potential v =
      omegaGeneralLimitPotential U μ hμ anchor v := rfl

theorem omegaGeneralLimitPinned_realEnergyOn
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (N : TreeN) (hN : TreeN.PathLE (μ TreeN.zero) N)
    (hU : omegaBoundedEnergy TreeN.zero (U N))
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaGeneralLimitPinned U μ hμ N hN hU anchor).potential F =
      omegaGeneralLimitEnergyOn U μ hμ F := by
  change omegaRealEnergyOn (omegaGeneralLimitPotential U μ hμ anchor) F = _
  exact omegaGeneralLimitPotential_realEnergyOn U μ hμ anchor F

theorem omegaGeneralLimitPinned_modulus_independent
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ ν : TreeN → TreeN)
    (hμ : OmegaGeneralEnergyCauchy U μ)
    (hν : OmegaGeneralEnergyCauchy U ν)
    (N : TreeN) (hNμ : TreeN.PathLE (μ TreeN.zero) N)
    (hNν : TreeN.PathLE (ν TreeN.zero) N)
    (hU : omegaBoundedEnergy TreeN.zero (U N))
    (anchor v : OmegaNode TreeN.zero) :
    (omegaGeneralLimitPinned U μ hμ N hNμ hU anchor).potential v =
      (omegaGeneralLimitPinned U ν hν N hNν hU anchor).potential v := by
  change omegaGeneralLimitPotential U μ hμ anchor v =
    omegaGeneralLimitPotential U ν hν anchor v
  exact omegaGeneralLimitPotential_modulus_independent U μ ν hμ hν anchor v

end Rootless
end LocalStar
