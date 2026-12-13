-- R69C (Claude): the restricted Haar assembly is an instance of UNIQUE choice.
-- Edge limits are unique, so assembling them into an edge field needs only the
-- principle "∀ e ∃! x, P e x → ∃ g, ∀ e, P e (g e)" (edges → TreeR).  In
-- set-theoretic constructive mathematics (functions = total functional
-- relations) this principle holds automatically; in Lean's Prop/Type split it
-- must be stated.  Under it, problem A is EXACTLY real completeness.
import ConsolidatedR69.PinnedCompleteLowerBound
import ConsolidatedR53.PinnedCompletionExactStrength
import Rootless_Global.G0j54EdgeCauchyApproximationScope

namespace LocalStar.Rootless

/-- Unique choice from primitive Ω-edges into `TreeR QStar`. -/
def r69C_EdgeUniqueChoice : Prop :=
  ∀ P : OmegaOrientedEdge TreeN.zero → TreeR QStar → Prop,
    (∀ e, ∃ x, P e x ∧ ∀ y, P e y → y = x) →
      ∃ g : OmegaOrientedEdge TreeN.zero → TreeR QStar, ∀ e, P e (g e)

/-- Unique choice yields the GLOBAL coherent edge-limit assembly of G53
(hence also its restriction to Haar-class sequences). -/
theorem r69C_globalAssembly_of_uniqueChoice (p : OmegaNode TreeN.zero)
    (uc : r69C_EdgeUniqueChoice) : r53CoherentEdgeLimitAssembly p := by
  intro V μ _ hpoint
  exact uc (fun e x => TreeR.ConvergesTo (fun n => omegaRealEdgeDrop (V n).potential e) x)
    (fun e => by
      obtain ⟨x, hx⟩ := hpoint e
      exact ⟨x, hx, fun y hy => TreeR.limit_unique hy hx⟩)

/-- Under edge unique choice, global pinned completeness is exactly real completeness. -/
theorem r69C_globalPinned_iff_scalar_of_uniqueChoice (p : OmegaNode TreeN.zero)
    (uc : r69C_EdgeUniqueChoice) :
    r51GlobalPinnedStrongComplete p ↔ TreeR.UnrestrictedCompleteness QStar := by
  rw [r53_global_pinned_complete_iff_scalar_and_assembly]
  exact ⟨fun h => h.1, fun h => ⟨h, r69C_globalAssembly_of_uniqueChoice p uc⟩⟩

/-- Under edge unique choice, problem A (pinned strong limits of Haar-class
sequences) is EXACTLY real completeness: A ⇒ UC is R68D; conversely UC plus
unique choice gives global pinned completeness, which restricts to A. -/
theorem r69C_pinnedStrong_iff_scalar_of_uniqueChoice (p : OmegaNode TreeN.zero)
    (uc : r69C_EdgeUniqueChoice) :
    r68D_PinnedStrongComplete p ↔ TreeR.UnrestrictedCompleteness QStar := by
  constructor
  · exact r68D_unrestricted_of_pinnedStrongComplete p
  · intro hs A μ hC
    exact ((r69C_globalPinned_iff_scalar_of_uniqueChoice p uc).mpr hs)
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ hC

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r69C_globalAssembly_of_uniqueChoice
#print axioms LocalStar.Rootless.r69C_globalPinned_iff_scalar_of_uniqueChoice
#print axioms LocalStar.Rootless.r69C_pinnedStrong_iff_scalar_of_uniqueChoice
