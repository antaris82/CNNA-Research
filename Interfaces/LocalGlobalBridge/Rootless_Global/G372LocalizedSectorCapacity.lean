import Rootless_Global.G367SectorCapacity
import Rootless_Global.G366SelectedVariationCompletion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaRegularSectorNode_height (axis : TreeN) (root : OmegaNode axis)
    (q : TreeN) (w : Word (Child q)) :
    omegaHeight axis (omegaSelectedWordNode axis root w) = omegaHeight axis root + TreeZ.ofN (Word.depth w) := by
  unfold omegaSelectedWordNode ArityEmbedding.wordOmega
  rw [omegaHeight_descend, ArityEmbedding.depth_mapWord]

theorem omegaRegularSectorNode_selected (root : OmegaNode TreeN.zero) (b : TreeN)
    (w : Word (Child (TreeN.succ b))) :
    OmegaSelectedDescendant root (omegaSelectedChildIndices b) (omegaSelectedWordNode TreeN.zero root w) := by
  induction w with
  | nil => exact OmegaSelectedDescendant.origin
  | cons c w ih =>
    rw [omegaSelectedWordNode_cons]
    exact OmegaSelectedDescendant.child ih c.idx (inL_mapL Child.idx (Child.mem_enum _ c))

theorem omegaRegularSectorNode_avoids_finite (root v : OmegaNode TreeN.zero) (q : TreeN)
    (S : List (OmegaNode TreeN.zero)) (hv : InL v S) (w : Word (Child q))
    (hw : Word.depth w = omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) S) :
    omegaSelectedWordNode TreeN.zero root w ≠ v := by
  intro he
  let ρ := omegaUnarySelectedRay root TreeN.zero
  have hh := congrArg (omegaHeight TreeN.zero) he
  rw [omegaRegularSectorNode_height, hw] at hh
  have hd : omegaHeight TreeN.zero v + -(omegaHeight TreeN.zero root) =
      TreeZ.ofN (omegaFiniteCutBound ρ S) := by
    rw [← hh, add_comm (omegaHeight TreeN.zero root), add_assoc, add_neg_cancel, add_zero]
  have hp := congrArg TreeZ.pos hd
  change omegaForwardAvoidBound ρ v = (TreeZ.ofN (omegaFiniteCutBound ρ S)).pos at hp
  rw [omegaOfN_pos] at hp
  have hlt := omegaFiniteCutBound_gt_mem ρ S v hv
  rw [hp] at hlt
  exact TreeN.lt_irrefl _ hlt

theorem omegaFiniteSelectedVariation_regular_capacity (root v : OmegaNode TreeN.zero)
    (b : TreeN) (U : OmegaNode TreeN.zero → QStar)
    (hU : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices b) U)
    (hv : OmegaSelectedDescendant root (omegaSelectedChildIndices b) v)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero U M) :
    (natCast (TreeN.succ b) + -𝟙) * (U v * U v) ≤ M := by
  obtain ⟨_, _, ⟨S, _, hz⟩⟩ := (omegaFiniteCoMoving_intrinsic_iff root (omegaSelectedChildIndices b)
    (omegaSelectedChildIndices_nodup b) U).mp hU
  let N := omegaFiniteCutBound (omegaUnarySelectedRay v TreeN.zero) S
  have hleaf : ∀ w, InL w (omegaSectorWords (TreeN.succ b) N) →
      U (omegaSelectedWordNode TreeN.zero v w) = 𝟘 := by
    intro w hw
    apply hz _ (omegaSelectedDescendant_compose root v _ (omegaSelectedChildIndices b) hv
      (omegaRegularSectorNode_selected v b w))
    intro hm
    exact omegaRegularSectorNode_avoids_finite v _ (TreeN.succ b) S hm w
      (omegaSectorWords_depth _ _ _ hw) rfl
  have h := omegaSectorCapacity_global TreeN.zero v (TreeN.succ b) N
    (natCast_pos (TreeN.zero_lt_succ b)) U 𝟘 M hleaf hM
  rw [neg_zero, add_zero] at h
  exact h

theorem omegaFiniteSelectedVariation_regular_difference_capacity (root v : OmegaNode TreeN.zero)
    (b : TreeN) (U V : OmegaNode TreeN.zero → QStar)
    (hU : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices b) U)
    (hV : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices b) V)
    (hv : OmegaSelectedDescendant root (omegaSelectedChildIndices b) v)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero (fun x => U x + -V x) M) :
    (natCast (TreeN.succ b) + -𝟙) * ((U v + -V v) * (U v + -V v)) ≤ M :=
  omegaFiniteSelectedVariation_regular_capacity root v b _
    (omegaFiniteSelectedVariation_sub root (omegaSelectedChildIndices b) (omegaSelectedChildIndices_nodup b) U V hU hV)
    hv M hM

end Rootless
end LocalStar
