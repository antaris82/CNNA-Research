-- R69: TEST CANDIDATE (NOT KERNEL-CHECKED)
-- Restricted Haar-class strong completeness: scalar limit plus coherent edge assembly.
-- This is an actual restriction of the G53 assembly proposition, not a claim
-- that scalar completeness itself provides a choice of edge limits.
import ConsolidatedR69.PinnedCompleteLowerBound
import ConsolidatedR53.PinnedCompletionExactStrength
import Rootless_Global.G0j54EdgeCauchyApproximationScope
import Rootless_Global.G0j56EdgeGradientFamilyClosure

namespace LocalStar.Rootless

/-- Coherent assembly on only the pinned sequences arising from Haar classes. -/
def r69HaarRestrictedEdgeAssembly (p : OmegaNode TreeN.zero) : Prop :=
  ∀ (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN),
    OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ →
    (∀ e : OmegaOrientedEdge TreeN.zero,
      ∃ x : TreeR QStar,
        TreeR.ConvergesTo
          (fun n => omegaRealEdgeDrop
            (omegaHaarNamedEnergyCompletion_pinned p (A n)).potential e) x) →
    OmegaPinnedRealEdgewiseGradientLimitExists
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n))

/-- The global assembly principle from G53 restricts to Haar-class sequences. -/
theorem r69_haarAssembly_of_global (p : OmegaNode TreeN.zero)
    (h : r53CoherentEdgeLimitAssembly p) : r69HaarRestrictedEdgeAssembly p := by
  intro A μ hC hpoint
  exact h (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ hC hpoint

/-- A pinned strong limit supplies a coherent global edge field. -/
theorem r69_haarAssembly_of_pinnedStrong (p : OmegaNode TreeN.zero)
    (h : r68D_PinnedStrongComplete p) : r69HaarRestrictedEdgeAssembly p := by
  intro A μ hC _
  obtain ⟨L, hL⟩ := h A μ hC
  exact ⟨fun e => omegaRealEdgeDrop L.potential e,
    omegaPinnedRealStrongConverges_edgewise _ _ hL⟩

/-- Scalar completeness supplies individual limits; restricted assembly combines them. -/
theorem r69_pinnedStrong_of_scalar_and_haarAssembly (p : OmegaNode TreeN.zero)
    (hs : TreeR.UnrestrictedCompleteness QStar)
    (ha : r69HaarRestrictedEdgeAssembly p) : r68D_PinnedStrongComplete p := by
  intro A μ hC
  let V : TreeN → OmegaPinnedRealEnergyCarrier p :=
    fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)
  apply (omegaPinnedRealEnergyCauchy_strongExists_iff_gradientExists V μ hC).mpr
  apply ha A μ hC
  intro e
  exact hs _ _ (omegaPinnedRealEnergyCauchy_edgeDrop_rcauchyMod V μ hC e)

/-- The exact extra obligation for problem A is restricted coherent assembly. -/
theorem r69_pinnedStrong_iff_scalar_and_haarAssembly (p : OmegaNode TreeN.zero) :
    r68D_PinnedStrongComplete p ↔
      (TreeR.UnrestrictedCompleteness QStar ∧ r69HaarRestrictedEdgeAssembly p) := by
  constructor
  · intro h
    exact ⟨r68D_unrestricted_of_pinnedStrongComplete p h,
      r69_haarAssembly_of_pinnedStrong p h⟩
  · intro h
    exact r69_pinnedStrong_of_scalar_and_haarAssembly p h.1 h.2

/-- Under scalar completeness, every individual edge limit is provably unique.
    This does NOT construct a simultaneous function of all those limits. -/
theorem r69_eachEdge_unique_of_scalar (p : OmegaNode TreeN.zero)
    (hs : TreeR.UnrestrictedCompleteness QStar)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN)
    (hC : OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ)
    (e : OmegaOrientedEdge TreeN.zero) :
    ∃ x : TreeR QStar,
      TreeR.ConvergesTo
        (fun n => omegaRealEdgeDrop
          (omegaHaarNamedEnergyCompletion_pinned p (A n)).potential e) x ∧
      ∀ y : TreeR QStar,
        TreeR.ConvergesTo
          (fun n => omegaRealEdgeDrop
            (omegaHaarNamedEnergyCompletion_pinned p (A n)).potential e) y → y = x := by
  let V : TreeN → OmegaPinnedRealEnergyCarrier p :=
    fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)
  obtain ⟨x,hx⟩ := hs _ _ (omegaPinnedRealEnergyCauchy_edgeDrop_rcauchyMod V μ hC e)
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact TreeR.limit_unique hy hx

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r69_haarAssembly_of_global
#print axioms LocalStar.Rootless.r69_haarAssembly_of_pinnedStrong
#print axioms LocalStar.Rootless.r69_pinnedStrong_of_scalar_and_haarAssembly
#print axioms LocalStar.Rootless.r69_pinnedStrong_iff_scalar_and_haarAssembly
#print axioms LocalStar.Rootless.r69_eachEdge_unique_of_scalar
