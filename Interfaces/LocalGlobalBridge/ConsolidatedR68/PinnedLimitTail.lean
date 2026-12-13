-- R68C (Claude): narrowing R67D problem B.
-- The pinned strong limit of ANY sequence of named Haar classes is tail-tight,
-- choice-free (R58 strong closedness).  Hence problem B is exactly the step
-- tail-tight ⇒ truncation data for such limits; under ChoiceNN it is automatic,
-- so that HaarClassComplete reduces to problem A (existence of a pinned strong limit).
import ConsolidatedR67.HaarCompletenessSandwich
import Rootless_Global.G546HaarTrackedEnergyCompletion

namespace LocalStar.Rootless

/-- Choice-free: every pinned strong limit of Haar classes is tail-tight. -/
theorem r68C_pinnedLimit_of_haarClasses_tailTight
    (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p)
    (U : OmegaPinnedRealEnergyCarrier p)
    (hU : OmegaPinnedRealStrongConverges
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) U) :
    OmegaRealTailTight U.potential :=
  r56_tailTight_strongClosed p _ U hU (fun n => r56_haarClass_tailTight p (A n))

/-- Under ChoiceNN problem B is automatic: the limit carries truncation data. -/
theorem r68C_pinnedLimit_truncationData_of_choice (hc : TreeR.ChoiceNN)
    (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p)
    (U : OmegaPinnedRealEnergyCarrier p)
    (hU : OmegaPinnedRealStrongConverges
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) U) :
    Nonempty (OmegaPrimitiveTruncationData p U.potential) :=
  (omegaHaarNamedEnergyCompletion_range p U).mp
    (r56_haarImage_strongClosed_of_choice p hc _ U hU (fun n => ⟨A n, rfl⟩))

/-- Under ChoiceNN, Haar class-sequence completeness is equivalent to problem A alone:
every modulated Haar-Cauchy class sequence has a pinned strong limit. -/
theorem r68C_haarClassComplete_iff_pinnedLimit_of_choice (hc : TreeR.ChoiceNN)
    (p : OmegaNode TreeN.zero) :
    r67C_HaarClassComplete p ↔
      ∀ (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN),
        OmegaPinnedRealEnergyCauchy
          (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ →
        ∃ U : OmegaPinnedRealEnergyCarrier p,
          OmegaPinnedRealStrongConverges
            (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) U := by
  constructor
  · intro h A μ hC
    obtain ⟨L, hL⟩ := h A μ hC
    exact ⟨omegaHaarNamedEnergyCompletion_pinned p L, hL⟩
  · intro h A μ hC
    obtain ⟨U, hU⟩ := h A μ hC
    obtain ⟨L, hL⟩ := r56_haarImage_strongClosed_of_choice p hc _ U hU (fun n => ⟨A n, rfl⟩)
    refine ⟨L, ?_⟩
    unfold OmegaHaarCompletionConverges
    rw [hL]
    exact hU

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r68C_pinnedLimit_of_haarClasses_tailTight
#print axioms LocalStar.Rootless.r68C_pinnedLimit_truncationData_of_choice
#print axioms LocalStar.Rootless.r68C_haarClassComplete_iff_pinnedLimit_of_choice
