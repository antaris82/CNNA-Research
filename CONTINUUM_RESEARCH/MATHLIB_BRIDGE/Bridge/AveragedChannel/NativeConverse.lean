import Bridge.AveragedChannel.Native
import Phase3_0082.SectorFlowCharacterization
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/NativeConverse.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.NativeConverse.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless CNNAComparison CNNAComparison.IndexPort CSR CRing
open scoped BigOperators
namespace CNNA.CL89

def SelectedSupport (p : OmegaNode TreeN.zero) (b : TreeN)
    (X : OmegaHaarNamedEnergyCompletion p) : Prop :=
  ∀ e, ¬ SelectedHistory b e → r164EdgeCoord p X e = 𝟘

theorem native_balance_of_flow (p : OmegaNode TreeN.zero) (b : TreeN)
    (X : OmegaHaarNamedEnergyCompletion p) (hX : SelectedSupport p b X)
    (hflow : Flow (childEquiv b) (nativeSelected p b X)) (e : p3emEdge) :
    r164EdgeCoord p X e = SComplex.sumRL (omegaSelectedChildIndices (TreeN.succ b))
      (fun c => r164EdgeCoord p X (p3emChildEdge c e)) := by
  by_cases he : SelectedHistory b e
  · have hh := hflow ⟨e,he⟩
    apply real_injective
    rw [eval_selected_sum]
    apply Complex.ofReal_injective
    push_cast
    exact hh
  · rw [hX e he]
    symm
    apply SComplex.sumRL_eq_zero
    intro c _
    apply hX
    intro hh
    exact he (selectedParent b ⟨p3emChildEdge c e,hh⟩ |>.property |> fun hp => by
      change SelectedHistory b (p3emParentEdge (p3emChildEdge c e)) at hp
      rwa [p3em_parent_child] at hp)

theorem native_fixed_iff_after_cone_support (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) (hX : SelectedSupport p a.b X)
    (hcut : ∀ e, (∀ n, ¬ ListOps.InL e
      (omegaSectorEdgeCut TreeN.zero a.root (arity a.b) n)) →
        omegaRealEdgeDrop (r241SectorInput p a X) e = 𝟘) :
    omegaHaarCompletion_reminimize p a X = X ↔
      harmonic (selectedOperators a.b) (nativeSelected p a.b X) = nativeSelected p a.b X := by
  constructor
  · intro hm
    have hh := native_reminimize_fixed p a X
    rwa [hm] at hh
  · intro hm
    have hf := (harmonic_fixed_iff_flow (childEquiv a.b) (degree_ge_two a.b) _).mp hm
    apply (p3cf_reminimize_fixed_iff_flow p a X).mpr
    refine ⟨hcut,?_⟩
    intro v
    unfold omegaRealSelectedNodeKirchhoff
    have he := native_balance_of_flow p a.b X hX hf
      (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v)
    have hcoord (e : p3emEdge) :
        omegaRealEdgeDrop (r241SectorInput p a X) e = r164EdgeCoord p X e := by
      unfold r241SectorInput
      rw [omegaPinnedRealRebase_edgeDrop, ← r164EdgeCoord_drop]
    rw [hcoord]
    calc
      _ = SComplex.sumRL (omegaSelectedChildIndices (TreeN.succ a.b))
        (fun c => r164EdgeCoord p X (p3emChildEdge c
          (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v))) := he
      _ = _ := by
        apply SComplex.sumRL_congr
        intro c _
        rw [hcoord]
        unfold p3emChildEdge
        rw [omegaStep_parent]

end CNNA.CL89
