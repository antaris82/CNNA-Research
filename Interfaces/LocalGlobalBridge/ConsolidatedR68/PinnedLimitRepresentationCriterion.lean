import ConsolidatedR67.HaarCompletenessSandwich
import Rootless_Global.G546HaarTrackedEnergyCompletion
import Rootless_Global.G548HaarCompletionDiagonal

namespace LocalStar.Rootless

theorem r67D_limitWithTruncation_yields_classLimit
    (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p)
    (U : OmegaPinnedRealEnergyCarrier p)
    (hU : OmegaPinnedRealStrongConverges
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) U)
    (hData : Nonempty (OmegaPrimitiveTruncationData p U.potential)) :
    ∃ L : OmegaHaarNamedEnergyCompletion p,
      OmegaHaarCompletionConverges p A L := by
  obtain ⟨L, hL⟩ := (omegaHaarNamedEnergyCompletion_range p U).mpr hData
  refine ⟨L, ?_⟩
  unfold OmegaHaarCompletionConverges
  rw [hL]
  exact hU

theorem r67D_haarClassComplete_iff_pinnedLimitWithTruncation
    (p : OmegaNode TreeN.zero) :
    r67C_HaarClassComplete p ↔
      ∀ (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN),
        OmegaPinnedRealEnergyCauchy
          (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ →
        ∃ U : OmegaPinnedRealEnergyCarrier p,
          OmegaPinnedRealStrongConverges
            (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) U ∧
          Nonempty (OmegaPrimitiveTruncationData p U.potential) := by
  constructor
  · intro h A μ hC
    obtain ⟨L, hL⟩ := h A μ hC
    refine ⟨omegaHaarNamedEnergyCompletion_pinned p L, hL, ?_⟩
    exact (omegaHaarNamedEnergyCompletion_range p _).mp ⟨L, rfl⟩
  · intro h A μ hC
    obtain ⟨U, hU, hData⟩ := h A μ hC
    exact r67D_limitWithTruncation_yields_classLimit p A U hU hData

#print axioms LocalStar.Rootless.r67D_limitWithTruncation_yields_classLimit
#print axioms LocalStar.Rootless.r67D_haarClassComplete_iff_pinnedLimitWithTruncation
