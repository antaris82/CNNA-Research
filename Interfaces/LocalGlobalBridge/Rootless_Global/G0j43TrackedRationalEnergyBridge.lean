import Rootless_Global.G0j42PinnedRealModuleLaws

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaPinnedRealEnergyCauchy
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN) : Prop :=
  ∀ k n m : TreeN,
    TreeN.PathLE (μ k) n → TreeN.PathLE (μ k) m →
    ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaRealEnergyOn
        (fun v => (V n).potential v + -(V m).potential v) F ≤
        TreeR.ofQ (eps (K := QStar) k)

structure OmegaTrackedRationalEnergyData where
  potential : TreeN → OmegaNode TreeN.zero → QStar
  modulus : TreeN → TreeN
  cauchy : OmegaGeneralEnergyCauchy potential modulus
  bounded : ∀ n, omegaBoundedEnergy TreeN.zero (potential n)

def omegaTrackedRationalStage
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n : TreeN) :
    OmegaPinnedRealEnergyCarrier anchor :=
  omegaPinnedRationalPotential anchor (T.potential n) (T.bounded n)

def omegaTrackedRationalLimit
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealEnergyCarrier anchor :=
  omegaGeneralLimitPinned T.potential T.modulus T.cauchy
    (T.modulus TreeN.zero) (TreeN.le_refl _) (T.bounded (T.modulus TreeN.zero)) anchor

def omegaTrackedRationalDifference
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n m : TreeN) :
    OmegaNode TreeN.zero → TreeR QStar :=
  fun v => (omegaTrackedRationalStage T anchor n).potential v +
    -(omegaTrackedRationalStage T anchor m).potential v

def omegaTrackedRationalLimitDifference
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n : TreeN) :
    OmegaNode TreeN.zero → TreeR QStar :=
  fun v => (omegaTrackedRationalLimit T anchor).potential v +
    -(omegaTrackedRationalStage T anchor n).potential v

theorem omegaRealEdgeDrop_sub
    (V W : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (fun v => V v + -W v) e =
      omegaRealEdgeDrop V e + -omegaRealEdgeDrop W e := by
  rw [omegaRealEdgeDrop_add V (fun v => -W v) e,
    omegaRealEdgeDrop_neg W e]

theorem omegaTrackedRationalDifference_drop
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n m : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaTrackedRationalDifference T anchor n m) e =
      TreeR.ofQ (omegaEdgeDrop TreeN.zero
        (fun v => T.potential n v + -T.potential m v) e) := by
  change omegaRealEdgeDrop
    (fun v => (TreeR.ofQ (T.potential n v) +
        -TreeR.ofQ (T.potential n anchor)) +
      -(TreeR.ofQ (T.potential m v) +
        -TreeR.ofQ (T.potential m anchor))) e = _
  rw [omegaRealEdgeDrop_sub,
    omegaRealEdgeDrop_shift, omegaRealEdgeDrop_shift,
    omegaRealEdgeDrop_ofQ, omegaRealEdgeDrop_ofQ,
    omegaEdgeDrop_sub_potentials, TreeR.ofQ_add, TreeR.ofQ_neg]

theorem omegaTrackedRationalDifference_cost
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n m : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (omegaTrackedRationalDifference T anchor n m) e =
      TreeR.ofQ (omegaEdgeCost TreeN.zero
        (fun v => T.potential n v + -T.potential m v) e) := by
  unfold omegaRealEdgeCost omegaEdgeCost
  rw [omegaTrackedRationalDifference_drop]
  exact (TreeR.ofQ_mul _ _).symm

theorem omegaTrackedRationalDifference_energyOn
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n m : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaTrackedRationalDifference T anchor n m) F =
      TreeR.ofQ (omegaEnergyOn TreeN.zero
        (fun v => T.potential n v + -T.potential m v) F) := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaRealEdgeCost (omegaTrackedRationalDifference T anchor n m) e +
        omegaRealEnergyOn (omegaTrackedRationalDifference T anchor n m) es =
        TreeR.ofQ (omegaEdgeCost TreeN.zero
          (fun v => T.potential n v + -T.potential m v) e +
          omegaEnergyOn TreeN.zero
            (fun v => T.potential n v + -T.potential m v) es)
      rw [TreeR.ofQ_add, omegaTrackedRationalDifference_cost, ih]

theorem omegaTrackedRationalStages_cauchy
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealEnergyCauchy
      (omegaTrackedRationalStage T anchor) T.modulus := by
  intro k n m hn hm F hF
  change omegaRealEnergyOn (omegaTrackedRationalDifference T anchor n m) F ≤
    TreeR.ofQ (eps (K := QStar) k)
  rw [omegaTrackedRationalDifference_energyOn]
  exact TreeR.ofQ_le_ofQ (T.cauchy k n m hn hm F hF)

theorem omegaTrackedRationalLimit_potential
    (T : OmegaTrackedRationalEnergyData)
    (anchor v : OmegaNode TreeN.zero) :
    (omegaTrackedRationalLimit T anchor).potential v =
      omegaGeneralLimitPotential T.potential T.modulus T.cauchy anchor v := rfl

theorem omegaTrackedRationalLimitDifference_drop
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaTrackedRationalLimitDifference T anchor n) e =
      omegaGeneralLimitGradient T.potential T.modulus T.cauchy e +
        -TreeR.ofQ (omegaEdgeDrop TreeN.zero (T.potential n) e) := by
  change omegaRealEdgeDrop
    (fun v => omegaGeneralLimitPotential T.potential T.modulus T.cauchy anchor v +
      -(TreeR.ofQ (T.potential n v) +
        -TreeR.ofQ (T.potential n anchor))) e = _
  rw [omegaRealEdgeDrop_sub,
    omegaGeneralLimitPotential_realEdgeDrop,
    omegaRealEdgeDrop_shift, omegaRealEdgeDrop_ofQ]

theorem omegaTrackedRationalLimitDifference_cost
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (omegaTrackedRationalLimitDifference T anchor n) e =
      omegaGeneralLimitDifferenceEdgeCost
        T.potential T.modulus T.cauchy n e := by
  unfold omegaRealEdgeCost omegaGeneralLimitDifferenceEdgeCost
  rw [omegaTrackedRationalLimitDifference_drop]

theorem omegaTrackedRationalLimitDifference_energyOn
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaTrackedRationalLimitDifference T anchor n) F =
      omegaGeneralLimitDifferenceEnergyOn
        T.potential T.modulus T.cauchy n F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaRealEdgeCost (omegaTrackedRationalLimitDifference T anchor n) e +
        omegaRealEnergyOn (omegaTrackedRationalLimitDifference T anchor n) es =
        omegaGeneralLimitDifferenceEdgeCost T.potential T.modulus T.cauchy n e +
          omegaGeneralLimitDifferenceEnergyOn T.potential T.modulus T.cauchy n es
      rw [omegaTrackedRationalLimitDifference_cost, ih]

theorem omegaTrackedRationalLimit_strongEnergy
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero)
    (k n : TreeN) (hn : TreeN.PathLE (T.modulus k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (omegaTrackedRationalLimitDifference T anchor n) F ≤
      TreeR.ofQ (eps (K := QStar) k) := by
  rw [omegaTrackedRationalLimitDifference_energyOn]
  exact omegaGeneral_limitDifferenceEnergyOn_le_eps
    T.potential T.modulus T.cauchy k n hn F hF

theorem omegaTrackedRationalLimit_gauge
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) :
    (omegaTrackedRationalLimit T anchor).potential anchor = 𝟘 :=
  (omegaTrackedRationalLimit T anchor).gauge

theorem omegaTrackedRationalStage_gauge
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) (n : TreeN) :
    (omegaTrackedRationalStage T anchor n).potential anchor = 𝟘 :=
  (omegaTrackedRationalStage T anchor n).gauge

theorem omegaTrackedRationalLimit_modulusIndependent
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (hB : ∀ n, omegaBoundedEnergy TreeN.zero (U n))
    (μ ν : TreeN → TreeN)
    (hμ : OmegaGeneralEnergyCauchy U μ)
    (hν : OmegaGeneralEnergyCauchy U ν)
    (anchor : OmegaNode TreeN.zero) :
    omegaTrackedRationalLimit ⟨U, μ, hμ, hB⟩ anchor =
      omegaTrackedRationalLimit ⟨U, ν, hν, hB⟩ anchor := by
  apply omegaPinnedReal_ext
  intro v
  change omegaGeneralLimitPotential U μ hμ anchor v =
    omegaGeneralLimitPotential U ν hν anchor v
  exact omegaGeneralLimitPotential_modulus_independent U μ ν hμ hν anchor v

end Rootless
end LocalStar
