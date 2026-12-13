import ConsolidatedR70.EdgeUniqueChoice
import ConsolidatedR70.RestrictedHaarAssembly
import ConsolidatedR68.PinnedLimitRepresentationCriterion
import Rootless_Global.G744HaarCompletionRangePrinciples

namespace LocalStar.Rootless

/-- The exact named/supremum obligation for all pinned strong limits of
modulated Haar-class Cauchy sequences.  This is an additional premise, not
asserted unconditionally. -/
def r70HaarStrongLimitHasNamedSup (p : OmegaNode TreeN.zero) : Prop :=
  ∀ (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN)
    (U : OmegaPinnedRealEnergyCarrier p),
    OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ →
    OmegaPinnedRealStrongConverges
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) U →
    r26EdgeNaming (omegaRealEdgeDrop U.potential) ∧
      Nonempty (TreeR.SupData (OmegaRealSampleEnergySet U.potential))

/-- G744+G546 identify B with edge names and located energy supremum data.
No assertion that either item is available for an arbitrary tail-tight limit. -/
theorem r70_truncationData_iff_namedSup (p : OmegaNode TreeN.zero)
    (U : OmegaPinnedRealEnergyCarrier p) :
    Nonempty (OmegaPrimitiveTruncationData p U.potential) ↔
      (r26EdgeNaming (omegaRealEdgeDrop U.potential) ∧
        Nonempty (TreeR.SupData (OmegaRealSampleEnergySet U.potential))) := by
  constructor
  · intro hData
    have hr : r26HaarRepresentable p U :=
      (omegaHaarNamedEnergyCompletion_range p U).mpr hData
    exact (r26HaarRepresentable_iff_names_sup p U).mp hr
  · intro h
    have hr : r26HaarRepresentable p U :=
      (r26HaarRepresentable_iff_names_sup p U).mpr h
    exact (omegaHaarNamedEnergyCompletion_range p U).mp hr

/-- With scalar completeness and edge unique choice supplying problem A,
precisely the remaining names/supremum data suffice for Haar-class completeness. -/
theorem r70_haarComplete_of_scalar_uniqueChoice_namedSup
    (p : OmegaNode TreeN.zero)
    (uc : r69C_EdgeUniqueChoice)
    (hs : TreeR.UnrestrictedCompleteness QStar)
    (hB : r70HaarStrongLimitHasNamedSup p) :
    r67C_HaarClassComplete p := by
  intro A μ hC
  obtain ⟨U, hU⟩ :=
    ((r69C_pinnedStrong_iff_scalar_of_uniqueChoice p uc).mpr hs) A μ hC
  have hData : Nonempty (OmegaPrimitiveTruncationData p U.potential) :=
    (r70_truncationData_iff_namedSup p U).mpr (hB A μ U hC hU)
  exact r67D_limitWithTruncation_yields_classLimit p A U hU hData

/-- Conversely, Haar-class completeness provides the B-obligation for every
strong limit through the uniqueness of that pinned limit. -/
theorem r70_haarComplete_requires_namedSup
    (p : OmegaNode TreeN.zero)
    (h : r67C_HaarClassComplete p) :
    r70HaarStrongLimitHasNamedSup p := by
  intro A μ U hC hU
  obtain ⟨L, hL⟩ := h A μ hC
  have heq : U = omegaHaarNamedEnergyCompletion_pinned p L :=
    omegaPinnedRealStrongLimit_unique _ _ _ hU hL
  rw [heq]
  exact (r26HaarRepresentable_iff_names_sup p _).mp ⟨L, rfl⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r70_truncationData_iff_namedSup
#print axioms LocalStar.Rootless.r70_haarComplete_of_scalar_uniqueChoice_namedSup
#print axioms LocalStar.Rootless.r70_haarComplete_requires_namedSup
