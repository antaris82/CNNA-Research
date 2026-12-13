import Rootless_Global.G746BoundedEnergyTailTightLPO
import Rootless_Global.G325FiniteRealEdgeSurjectivity
import Rootless_Global.G0j56EdgeGradientFamilyClosure
import Rootless_Global.G333InfiniteEdgeEnergyIsometry

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

private def r28FiniteStage (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) (n : TreeN) :
    OmegaPinnedRealEnergyCarrier a :=
  omegaFiniteRealEdgeIntegral a (omegaEdgeExhaustion n) g

private theorem r28FiniteStage_edge_converges (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo (fun n => omegaRealEdgeDrop (r28FiniteStage a g n).potential e) (g e) := by
  obtain ⟨N, hN⟩ := omegaEdgeExhaustion_covers e
  intro k
  refine ⟨N, fun n hn => ?_⟩
  have h := omegaFiniteRealEdgeIntegral_on a (omegaEdgeExhaustion n)
    (omegaEdgeExhaustion_nodup n) g e (omegaEdgeExhaustion_nested N n hn e hN)
  change omegaRealEdgeDrop (r28FiniteStage a g n).potential e = g e at h
  show omegaRealEdgeDrop (r28FiniteStage a g n).potential e ≤ g e + TreeR.ofQ (eps k) ∧
    g e ≤ omegaRealEdgeDrop (r28FiniteStage a g n).potential e + TreeR.ofQ (eps k)
  rw [h]
  exact TreeR.rclose_self (g e) (eps k) (eps_nonneg k)

def r28GradientIntegral (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) : OmegaNode TreeN.zero → TreeR QStar :=
  omegaPinnedRealGradientLimitPotential a g

theorem r28GradientIntegral_gauge (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) : r28GradientIntegral a g a = 𝟘 :=
  omegaPinnedRealGradientLimitPotential_gauge (r28FiniteStage a g) g
    (r28FiniteStage_edge_converges a g)

theorem r28GradientIntegral_edge (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (r28GradientIntegral a g) e = g e :=
  omegaPinnedRealGradientLimitPotential_edge (r28FiniteStage a g) g
    (r28FiniteStage_edge_converges a g) e

theorem r28GradientIntegral_energyOn (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (r28GradientIntegral a g) F = SComplex.sumRL F (fun e => g e * g e) := by
  unfold omegaRealEnergyOn
  apply SComplex.sumRL_congr
  intro e _
  unfold omegaRealEdgeCost
  rw [r28GradientIntegral_edge a g e]

theorem r28GradientIntegral_sampleSet (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) :
    OmegaRealSampleEnergySet (r28GradientIntegral a g) = OmegaRealEdgeSquareSampleSet g := by
  funext E
  apply propext
  constructor
  · rintro ⟨F,hF,hE⟩
    exact ⟨F,hF,hE.trans (r28GradientIntegral_energyOn a g F)⟩
  · rintro ⟨F,hF,hE⟩
    exact ⟨F,hF,hE.trans (r28GradientIntegral_energyOn a g F).symm⟩

def r28SquareBound (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) : Prop :=
  ∃ M : TreeR QStar, ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
    SComplex.sumRL F (fun e => g e * g e) ≤ M

theorem r28GradientIntegral_bounded_iff (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) :
    OmegaRealBoundedEnergy (r28GradientIntegral a g) ↔ r28SquareBound g := by
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨M, fun F hF => ?_⟩
    rw [← r28GradientIntegral_energyOn a g F]
    exact hM F hF
  · rintro ⟨M,hM⟩
    refine ⟨M, fun F hF => ?_⟩
    rw [r28GradientIntegral_energyOn a g F]
    exact hM F hF

def r28PinnedIntegral (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) (hg : r28SquareBound g) :
    OmegaPinnedRealEnergyCarrier a where
  potential := r28GradientIntegral a g
  gauge := r28GradientIntegral_gauge a g
  finiteEnergy := (r28GradientIntegral_bounded_iff a g).mpr hg

theorem r28PinnedIntegral_edge (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) (hg : r28SquareBound g)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (r28PinnedIntegral a g hg).potential e = g e :=
  r28GradientIntegral_edge a g e

theorem r28Gradient_squareBound (a : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier a) :
    r28SquareBound (omegaRealEdgeDrop U.potential) := U.finiteEnergy

theorem r28PinnedIntegral_inverse (a : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier a) :
    r28PinnedIntegral a (omegaRealEdgeDrop U.potential) (r28Gradient_squareBound a U) = U := by
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  exact r28PinnedIntegral_edge a _ _ e

theorem r28PinnedGradient_existsUnique (a : OmegaNode TreeN.zero)
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) (hg : r28SquareBound g) :
    ∃ U : OmegaPinnedRealEnergyCarrier a,
      (∀ e, omegaRealEdgeDrop U.potential e = g e) ∧
      ∀ V : OmegaPinnedRealEnergyCarrier a, (∀ e, omegaRealEdgeDrop V.potential e = g e) → V = U := by
  refine ⟨r28PinnedIntegral a g hg, r28PinnedIntegral_edge a g hg, fun V hV => ?_⟩
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  exact (hV e).trans (r28PinnedIntegral_edge a g hg e).symm

def r28SquareCauchyPrinciple : Prop :=
  ∀ g : OmegaOrientedEdge TreeN.zero → TreeR QStar, r28SquareBound g →
    TreeR.RCauchy (fun n => SComplex.sumRL (omegaEdgeExhaustion n) (fun e => g e * g e))

theorem r28RealTail_iff_squareCauchy :
    (∀ U : OmegaNode TreeN.zero → TreeR QStar,
      OmegaRealBoundedEnergy U → OmegaRealTailTight U) ↔ r28SquareCauchyPrinciple := by
  constructor
  · intro h g hg
    let a : OmegaNode TreeN.zero := OmegaNode.spine TreeZ.zeroZ
    have hT := h (r28GradientIntegral a g) ((r28GradientIntegral_bounded_iff a g).mpr hg)
    have hC := (r27TailTight_iff_exhaustion_cauchy _).mp hT
    have he : (fun n => omegaRealEnergyOn (r28GradientIntegral a g) (omegaEdgeExhaustion n)) =
        (fun n => SComplex.sumRL (omegaEdgeExhaustion n) (fun e => g e * g e)) :=
      funext (fun n => r28GradientIntegral_energyOn a g (omegaEdgeExhaustion n))
    rw [he] at hC
    exact hC
  · intro h U hU
    exact (r27TailTight_iff_exhaustion_cauchy U).mpr (h (omegaRealEdgeDrop U) hU)

theorem r28PinnedTail_iff_squareCauchy (a : OmegaNode TreeN.zero) :
    (∀ U : OmegaPinnedRealEnergyCarrier a, OmegaRealTailTight U.potential) ↔ r28SquareCauchyPrinciple := by
  constructor
  · intro h g hg
    have hT := h (r28PinnedIntegral a g hg)
    have hC := (r27TailTight_iff_exhaustion_cauchy _).mp hT
    change TreeR.RCauchy (fun n => omegaRealEnergyOn (r28GradientIntegral a g) (omegaEdgeExhaustion n)) at hC
    have he : (fun n => omegaRealEnergyOn (r28GradientIntegral a g) (omegaEdgeExhaustion n)) =
        (fun n => SComplex.sumRL (omegaEdgeExhaustion n) (fun e => g e * g e)) :=
      funext (fun n => r28GradientIntegral_energyOn a g (omegaEdgeExhaustion n))
    rw [he] at hC
    exact hC
  · intro h U
    exact (r27TailTight_iff_exhaustion_cauchy U.potential).mpr
      (h (omegaRealEdgeDrop U.potential) (r28Gradient_squareBound a U))

theorem r28PinnedTail_iff_realTail (a : OmegaNode TreeN.zero) :
    (∀ U : OmegaPinnedRealEnergyCarrier a, OmegaRealTailTight U.potential) ↔
      (∀ U : OmegaNode TreeN.zero → TreeR QStar, OmegaRealBoundedEnergy U → OmegaRealTailTight U) :=
  (r28PinnedTail_iff_squareCauchy a).trans r28RealTail_iff_squareCauchy.symm

theorem r28SquareCauchy_implies_lpo (h : r28SquareCauchyPrinciple) : TreeR.LPO :=
  r27LPO_of_realTailTight (r28RealTail_iff_squareCauchy.mpr h)

theorem r28SquareCauchy_iff_lpo_of_lifting (hs : TreeR.SequenceLifting QStar) :
    r28SquareCauchyPrinciple ↔ TreeR.LPO :=
  r28RealTail_iff_squareCauchy.symm.trans (r27RealTailTight_iff_LPO_of_lifting hs)

theorem r28AllHaarRepresentable_iff_edgeContracts (a : OmegaNode TreeN.zero) :
    (∀ U : OmegaPinnedRealEnergyCarrier a, r26HaarRepresentable a U) ↔
      ∀ g : OmegaOrientedEdge TreeN.zero → TreeR QStar, r28SquareBound g →
        r26EdgeNaming g ∧ Nonempty (TreeR.SupData (OmegaRealEdgeSquareSampleSet g)) := by
  constructor
  · intro H g hg
    let U := r28PinnedIntegral a g hg
    have he : omegaRealEdgeDrop U.potential = g := funext (r28PinnedIntegral_edge a g hg)
    have hs : OmegaRealSampleEnergySet U.potential = OmegaRealEdgeSquareSampleSet g :=
      r28GradientIntegral_sampleSet a g
    have hh := (r26HaarRepresentable_iff_names_sup a U).mp (H U)
    rw [he,hs] at hh
    exact hh
  · intro H U
    exact (r26HaarRepresentable_iff_names_sup a U).mpr
      (H (omegaRealEdgeDrop U.potential) (r28Gradient_squareBound a U))

theorem r28AllHaarRepresentable_anchor_independent (a b : OmegaNode TreeN.zero) :
    (∀ U : OmegaPinnedRealEnergyCarrier a, r26HaarRepresentable a U) ↔
      (∀ U : OmegaPinnedRealEnergyCarrier b, r26HaarRepresentable b U) :=
  (r28AllHaarRepresentable_iff_edgeContracts a).trans
    (r28AllHaarRepresentable_iff_edgeContracts b).symm

theorem r28AllHaarRepresentable_implies_lpo (a : OmegaNode TreeN.zero)
    (H : ∀ U : OmegaPinnedRealEnergyCarrier a, r26HaarRepresentable a U) : TreeR.LPO :=
  r27LPO_of_pinnedTailTight a (fun U => ((r26HaarRepresentable_iff_names_locatedTail a U).mp (H U)).2.2)

theorem r28AllHaarRepresentable_iff_lpo_of_choice (hc : TreeR.ChoiceNN) (a : OmegaNode TreeN.zero) :
    (∀ U : OmegaPinnedRealEnergyCarrier a, r26HaarRepresentable a U) ↔ TreeR.LPO :=
  ⟨r28AllHaarRepresentable_implies_lpo a, fun hl U => r27AllHaarRepresentable_of_lpo_choice hl hc a U⟩

end Rootless
end LocalStar
