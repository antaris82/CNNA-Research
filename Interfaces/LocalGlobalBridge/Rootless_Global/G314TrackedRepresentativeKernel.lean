import Rootless_Global.G291StrongPairEnergy
import Rootless_Global.G306TightEnergySuprema

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaTrackedPairEquivalent (T S : OmegaTrackedRationalEnergyData)
    (a : OmegaNode TreeN.zero) : Prop :=
  ∀ k : TreeN, ∃ N : TreeN, ∀ n, TreeN.PathLE N n →
    ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaRealEnergyOn (fun v => (omegaTrackedRationalStage T a n).potential v +
        -(omegaTrackedRationalStage S a n).potential v) F ≤
          TreeR.ofQ (eps (K := QStar) k)

theorem omegaTrackedPairEquivalent_iff_limit_eq
    (T S : OmegaTrackedRationalEnergyData) (a : OmegaNode TreeN.zero) :
    OmegaTrackedPairEquivalent T S a ↔
      omegaTrackedRationalLimit T a = omegaTrackedRationalLimit S a := by
  let V := fun n => omegaPinnedRealAdd (omegaTrackedRationalStage T a n)
    (omegaPinnedRealNeg (omegaTrackedRationalStage S a n))
  let L := omegaPinnedRealAdd (omegaTrackedRationalLimit T a)
    (omegaPinnedRealNeg (omegaTrackedRationalLimit S a))
  have hL : OmegaPinnedRealStrongConverges V L := omegaTrackedPair_strongConverges T S a
  have hconv : OmegaTrackedPairEquivalent T S a ↔
      OmegaPinnedRealStrongConverges V (omegaPinnedRealZero a) := by
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, ?_⟩
      intro n hn F hF
      change omegaRealEnergyOn (fun v => (𝟘 : TreeR QStar) +
        -((omegaTrackedRationalStage T a n).potential v +
          -(omegaTrackedRationalStage S a n).potential v)) F ≤ _
      have he : (fun v => (𝟘 : TreeR QStar) +
          -((omegaTrackedRationalStage T a n).potential v +
            -(omegaTrackedRationalStage S a n).potential v)) =
          (fun v => -((omegaTrackedRationalStage T a n).potential v +
            -(omegaTrackedRationalStage S a n).potential v)) := by
        funext v
        exact zero_add _
      rw [he, omegaRealEnergyOn_neg]
      exact hN n hn F hF
    · intro h k
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, ?_⟩
      intro n hn F hF
      have hh := hN n hn F hF
      change omegaRealEnergyOn (fun v => (𝟘 : TreeR QStar) +
        -((omegaTrackedRationalStage T a n).potential v +
          -(omegaTrackedRationalStage S a n).potential v)) F ≤ _ at hh
      have he : (fun v => (𝟘 : TreeR QStar) +
          -((omegaTrackedRationalStage T a n).potential v +
            -(omegaTrackedRationalStage S a n).potential v)) =
          (fun v => -((omegaTrackedRationalStage T a n).potential v +
            -(omegaTrackedRationalStage S a n).potential v)) := by
        funext v
        exact zero_add _
      rw [he, omegaRealEnergyOn_neg] at hh
      exact hh
  constructor
  · intro h
    have hz : L = omegaPinnedRealZero a := omegaPinnedRealStrongLimit_unique V L _ hL (hconv.mp h)
    apply omegaPinnedReal_ext
    intro v
    have hv := congrArg (fun X : OmegaPinnedRealEnergyCarrier a => X.potential v) hz
    change (omegaTrackedRationalLimit T a).potential v +
      -(omegaTrackedRationalLimit S a).potential v = 𝟘 at hv
    exact (sub_eq_zero_iff _ _).mp hv
  · intro h
    apply hconv.mpr
    have hz : L = omegaPinnedRealZero a := by
      change omegaPinnedRealAdd (omegaTrackedRationalLimit T a)
        (omegaPinnedRealNeg (omegaTrackedRationalLimit S a)) = _
      rw [h]
      exact omegaPinnedRealAdd_neg_right _
    rw [← hz]
    exact hL

theorem omegaTrackedPairEquivalent_iff_gradients
    (T S : OmegaTrackedRationalEnergyData) (a : OmegaNode TreeN.zero) :
    OmegaTrackedPairEquivalent T S a ↔
      ∀ e, omegaGeneralLimitGradient T.potential T.modulus T.cauchy e =
        omegaGeneralLimitGradient S.potential S.modulus S.cauchy e := by
  rw [omegaTrackedPairEquivalent_iff_limit_eq]
  constructor
  · intro h e
    have hh := congrArg (fun X : OmegaPinnedRealEnergyCarrier a => omegaRealEdgeDrop X.potential e) h
    change omegaRealEdgeDrop (omegaGeneralLimitPotential T.potential T.modulus T.cauchy a) e =
      omegaRealEdgeDrop (omegaGeneralLimitPotential S.potential S.modulus S.cauchy a) e at hh
    rw [omegaGeneralLimitPotential_realEdgeDrop, omegaGeneralLimitPotential_realEdgeDrop] at hh
    exact hh
  · intro h
    apply omegaPinnedReal_eq_of_edgeDrops
    intro e
    change omegaRealEdgeDrop (omegaGeneralLimitPotential T.potential T.modulus T.cauchy a) e =
      omegaRealEdgeDrop (omegaGeneralLimitPotential S.potential S.modulus S.cauchy a) e
    rw [omegaGeneralLimitPotential_realEdgeDrop, omegaGeneralLimitPotential_realEdgeDrop]
    exact h e

theorem omegaTrackedPairEquivalent_anchor_independent
    (T S : OmegaTrackedRationalEnergyData) (a b : OmegaNode TreeN.zero) :
    OmegaTrackedPairEquivalent T S a ↔ OmegaTrackedPairEquivalent T S b := by
  rw [omegaTrackedPairEquivalent_iff_gradients, omegaTrackedPairEquivalent_iff_gradients]

def OmegaTrackedEnergyQuotient (a : OmegaNode TreeN.zero) : Type :=
  Quot (fun T S : OmegaTrackedRationalEnergyData => OmegaTrackedPairEquivalent T S a)

def omegaTrackedEnergyQuotientLimit (a : OmegaNode TreeN.zero) :
    OmegaTrackedEnergyQuotient a → OmegaPinnedRealEnergyCarrier a :=
  Quot.lift (fun T : OmegaTrackedRationalEnergyData => omegaTrackedRationalLimit T a)
    (fun T S h => (omegaTrackedPairEquivalent_iff_limit_eq T S a).mp h)

theorem omegaTrackedEnergyQuotientLimit_injective (a : OmegaNode TreeN.zero) :
    Function.Injective (omegaTrackedEnergyQuotientLimit a) := by
  intro x y
  refine Quot.inductionOn x ?_
  intro T
  refine Quot.inductionOn y ?_
  intro S h
  apply Quot.sound
  exact (omegaTrackedPairEquivalent_iff_limit_eq T S a).mpr h

theorem omegaTrackedEnergyQuotientLimit_gradient_injective (a : OmegaNode TreeN.zero) :
    Function.Injective (fun x : OmegaTrackedEnergyQuotient a =>
      fun e => omegaRealEdgeDrop (omegaTrackedEnergyQuotientLimit a x).potential e) := by
  intro x y h
  apply omegaTrackedEnergyQuotientLimit_injective a
  exact omegaPinnedRealGradient_injective a h

theorem omegaTrackedPair_globalEnergies_converge
    (T S : OmegaTrackedRationalEnergyData) (a : OmegaNode TreeN.zero)
    (E : TreeN → TreeR QStar)
    (hE : ∀ n, TreeR.IsLUB (OmegaRealSampleEnergySet
      (omegaPinnedRealAdd (omegaTrackedRationalStage T a n)
        (omegaPinnedRealNeg (omegaTrackedRationalStage S a n))).potential) (E n))
    (D : TreeR.SupData (OmegaRealSampleEnergySet
      (omegaPinnedRealAdd (omegaTrackedRationalLimit T a)
        (omegaPinnedRealNeg (omegaTrackedRationalLimit S a))).potential)) :
    TreeR.ConvergesTo E D.sup :=
  omegaPinnedRealStrong_supData_energy_converges
    (fun n => omegaPinnedRealAdd (omegaTrackedRationalStage T a n)
      (omegaPinnedRealNeg (omegaTrackedRationalStage S a n)))
    (omegaPinnedRealAdd (omegaTrackedRationalLimit T a)
      (omegaPinnedRealNeg (omegaTrackedRationalLimit S a)))
    (omegaTrackedPair_strongConverges T S a) E hE D

end Rootless
end LocalStar
