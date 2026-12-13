import ConsolidatedR51.PinnedCompletenessNecessary
import Rootless_Global.G0j56EdgeGradientFamilyClosure
import Rootless_Global.G0j54EdgeCauchyApproximationScope

open CSR CRing TField TOField TreeR

namespace LocalStar.Rootless

/-- Assembly of pointwise limits is an explicit additional principle; a family
of merely propositional witnesses does not by itself define a function. -/
def r53CoherentEdgeLimitAssembly (p : OmegaNode TreeN.zero) : Prop :=
  ∀ (V : TreeN → OmegaPinnedRealEnergyCarrier p) (μ : TreeN → TreeN),
    OmegaPinnedRealEnergyCauchy V μ →
      (∀ e : OmegaOrientedEdge TreeN.zero,
        ∃ x : TreeR QStar,
          TreeR.ConvergesTo
            (fun n => omegaRealEdgeDrop (V n).potential e) x) →
      OmegaPinnedRealEdgewiseGradientLimitExists V

/-- The global completion problem is EXACTLY scalar completeness plus the
restricted simultaneous assembly principle for its edge-coordinate limits. -/
theorem r53_global_pinned_complete_iff_scalar_and_assembly
    (p : OmegaNode TreeN.zero) :
    r51GlobalPinnedStrongComplete p ↔
      (TreeR.UnrestrictedCompleteness QStar ∧ r53CoherentEdgeLimitAssembly p) := by
  constructor
  · intro h
    refine ⟨r51_global_pinned_complete_requires_scalar p h, ?_⟩
    intro V μ hc _
    obtain ⟨L, hL⟩ := h V μ hc
    refine ⟨fun e => omegaRealEdgeDrop L.potential e, ?_⟩
    exact omegaPinnedRealStrongConverges_edgewise V L hL
  · rintro ⟨hs, ha⟩ V μ hc
    apply (omegaPinnedRealEnergyCauchy_strongExists_iff_gradientExists V μ hc).mpr
    apply ha V μ hc
    intro e
    exact hs _ _ (omegaPinnedRealEnergyCauchy_edgeDrop_rcauchyMod V μ hc e)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r53_global_pinned_complete_iff_scalar_and_assembly
