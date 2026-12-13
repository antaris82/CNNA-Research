import Rootless_Global.G324FiniteRealEdgeIntegration
import Rootless_Global.G304FiniteSupportEnergyLimit

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFiniteEdgeRealSpan_zero (a : OmegaNode TreeN.zero) :
    OmegaFiniteEdgeRealSpan a (omegaPinnedRealZero a) := by
  have h : OmegaFiniteEdgeRealSpan a (omegaPinnedRealRebase
      (omegaOneEdgeReal a TreeN.zero (𝟘 : TreeR QStar)) a) :=
    OmegaFiniteEdgeRealSpan.edge a TreeN.zero 𝟘
  unfold omegaOneEdgeReal at h
  rw [omegaPinnedRealScale_zero, omegaPinnedRealRebase_zero] at h
  exact h

theorem omegaFiniteRealEdgeIntegral_span (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar) :
    OmegaFiniteEdgeRealSpan a (omegaFiniteRealEdgeIntegral a F f) := by
  induction F with
  | nil => exact omegaFiniteEdgeRealSpan_zero a
  | cons e es ih =>
    exact OmegaFiniteEdgeRealSpan.add
      (OmegaFiniteEdgeRealSpan.edge e.1 e.2 (-f e)) ih

theorem omegaFiniteRealEdgeIntegral_tracked (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar) :
    ∃ x : OmegaTrackedEnergyQuotient a,
      omegaTrackedEnergyQuotientLimit a x = omegaFiniteRealEdgeIntegral a F f :=
  omegaFiniteEdgeRealSpan_tracked_lift a _ (omegaFiniteRealEdgeIntegral_span a F f)

theorem omegaRealEdge_membership_decidable (e : OmegaOrientedEdge TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) : InL e F ∨ ¬ InL e F := by
  induction F with
  | nil => exact Or.inr (fun h => h)
  | cons d ds ih =>
    by_cases h : e = d
    · exact Or.inl (Or.inl h)
    · cases ih with
      | inl hi => exact Or.inl (Or.inr hi)
      | inr hi => exact Or.inr (fun hx => hx.elim h hi)

theorem omegaFiniteRealGradient_tracked_surjective (a : OmegaNode TreeN.zero)
    (A : OmegaPinnedRealEnergyCarrier a) (hA : OmegaPinnedRealFiniteGradient A) :
    ∃ x : OmegaTrackedEnergyQuotient a, omegaTrackedEnergyQuotientLimit a x = A := by
  obtain ⟨F, hF⟩ := hA
  let S := FTree.dedupL F
  let f := fun e => omegaRealEdgeDrop A.potential e
  have hs : ∀ e, ¬ InL e S → f e = 𝟘 := by
    intro e he
    exact hF e (fun hm => he ((FTree.mem_dedupL F e).mpr hm))
  have hEq : omegaFiniteRealEdgeIntegral a S f = A := by
    apply omegaPinnedReal_eq_of_edgeDrops
    intro e
    cases omegaRealEdge_membership_decidable e S with
    | inl he => exact omegaFiniteRealEdgeIntegral_on a S (FTree.nodup_dedupL F) f e he
    | inr he =>
      rw [omegaFiniteRealEdgeIntegral_outside a S f e he]
      exact (hs e he).symm
  obtain ⟨x, hx⟩ := omegaFiniteRealEdgeIntegral_tracked a S f
  exact ⟨x, hx.trans hEq⟩

theorem omegaFiniteRealEdgeIntegral_energy_isLUB (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaFiniteRealEdgeIntegral a F f).potential)
      (omegaRealEnergyOn (omegaFiniteRealEdgeIntegral a F f).potential F) :=
  omegaFiniteGradientEnergy_isLUB _ F hF
    (fun e he => omegaFiniteRealEdgeIntegral_outside a F f e he)

theorem omegaFiniteRealEdgeIntegral_energy_exact (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar) :
    omegaRealEnergyOn (omegaFiniteRealEdgeIntegral a F f).potential F =
      SComplex.sumRL F (fun e => f e * f e) := by
  unfold omegaRealEnergyOn
  apply SComplex.sumRL_congr
  intro e he
  unfold omegaRealEdgeCost
  rw [omegaFiniteRealEdgeIntegral_on a F hF f e he]

theorem omegaFiniteRealEdgeData_tracked_isometry (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hf : ∀ e, ¬ InL e F → f e = 𝟘) :
    ∃ x : OmegaTrackedEnergyQuotient a,
      (∀ e, omegaRealEdgeDrop (omegaTrackedEnergyQuotientLimit a x).potential e = f e) ∧
      TreeR.IsLUB (OmegaRealSampleEnergySet (omegaTrackedEnergyQuotientLimit a x).potential)
        (SComplex.sumRL F (fun e => f e * f e)) := by
  obtain ⟨x, hx⟩ := omegaFiniteRealEdgeIntegral_tracked a F f
  refine ⟨x, ?_, ?_⟩
  · intro e
    rw [hx]
    cases omegaRealEdge_membership_decidable e F with
    | inl he => exact omegaFiniteRealEdgeIntegral_on a F hF f e he
    | inr he => rw [omegaFiniteRealEdgeIntegral_outside a F f e he, hf e he]
  · rw [hx, ← omegaFiniteRealEdgeIntegral_energy_exact a F hF f]
    exact omegaFiniteRealEdgeIntegral_energy_isLUB a F hF f

theorem omegaFiniteRealEdgeData_unique_tracked (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hf : ∀ e, ¬ InL e F → f e = 𝟘) :
    ∃ x : OmegaTrackedEnergyQuotient a,
      (∀ e, omegaRealEdgeDrop (omegaTrackedEnergyQuotientLimit a x).potential e = f e) ∧
      ∀ y : OmegaTrackedEnergyQuotient a,
        (∀ e, omegaRealEdgeDrop (omegaTrackedEnergyQuotientLimit a y).potential e = f e) → y = x := by
  obtain ⟨x, hx, _⟩ := omegaFiniteRealEdgeData_tracked_isometry a F hF f hf
  refine ⟨x, hx, ?_⟩
  intro y hy
  apply omegaTrackedEnergyQuotientLimit_gradient_injective a
  funext e
  exact (hy e).trans (hx e).symm

end Rootless
end LocalStar
