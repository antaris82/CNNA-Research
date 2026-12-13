import Rootless_Global.G322TrackedAddition
import Rootless_Global.G289OneEdgeCompletion
import Rootless_Global.G0j44GaugeTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaTrackedQuotient_add_lift (a : OmegaNode TreeN.zero)
    (x y : OmegaTrackedEnergyQuotient a) :
    ∃ z, omegaTrackedEnergyQuotientLimit a z =
      omegaPinnedRealAdd (omegaTrackedEnergyQuotientLimit a x)
        (omegaTrackedEnergyQuotientLimit a y) := by
  refine Quot.inductionOn x ?_
  intro T
  refine Quot.inductionOn y ?_
  intro S
  exact ⟨Quot.mk _ (omegaTrackedSum T S), omegaTrackedSum_limit T S a⟩

inductive OmegaFiniteEdgeRealSpan (a : OmegaNode TreeN.zero) :
    OmegaPinnedRealEnergyCarrier a → Prop where
  | edge (v : OmegaNode TreeN.zero) (c : TreeN) (α : TreeR QStar) :
      OmegaFiniteEdgeRealSpan a (omegaPinnedRealRebase (omegaOneEdgeReal v c α) a)
  | add {A B : OmegaPinnedRealEnergyCarrier a} :
      OmegaFiniteEdgeRealSpan a A → OmegaFiniteEdgeRealSpan a B →
        OmegaFiniteEdgeRealSpan a (omegaPinnedRealAdd A B)

theorem omegaFiniteEdgeRealSpan_tracked_lift (a : OmegaNode TreeN.zero)
    (A : OmegaPinnedRealEnergyCarrier a) (h : OmegaFiniteEdgeRealSpan a A) :
    ∃ x : OmegaTrackedEnergyQuotient a, omegaTrackedEnergyQuotientLimit a x = A := by
  induction h with
  | edge v c α =>
    obtain ⟨T, hT, _⟩ := omegaOneEdgeReal_tracked_approximation v c α
    refine ⟨Quot.mk _ T, ?_⟩
    change omegaTrackedRationalLimit T a = _
    rw [← omegaPinnedRealRebase_trackedLimit T v a, hT]
  | add hA hB ihA ihB =>
    obtain ⟨x, hx⟩ := ihA
    obtain ⟨y, hy⟩ := ihB
    obtain ⟨z, hz⟩ := omegaTrackedQuotient_add_lift a x y
    refine ⟨z, ?_⟩
    rw [hz, hx, hy]

end Rootless
end LocalStar
