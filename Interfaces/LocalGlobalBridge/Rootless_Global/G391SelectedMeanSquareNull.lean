import Rootless_Global.G385CylinderMeanJensen
import Rootless_Global.G374SelectedIntrinsicClosure
import Rootless_Global.G372LocalizedSectorCapacity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaRegularSectorNode_avoids_after (root v : OmegaNode TreeN.zero) (q : TreeN)
    (S : List (OmegaNode TreeN.zero)) (hv : InL v S) (w : Word (Child q))
    (hw : TreeN.PathLE (omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) S)
      (Word.depth w)) :
    omegaSelectedWordNode TreeN.zero root w ≠ v := by
  intro he
  let ρ := omegaUnarySelectedRay root TreeN.zero
  have hh := congrArg (omegaHeight TreeN.zero) he
  rw [omegaRegularSectorNode_height] at hh
  have hd : omegaHeight TreeN.zero v + -(omegaHeight TreeN.zero root) =
      TreeZ.ofN (Word.depth w) := by
    rw [← hh, add_comm (omegaHeight TreeN.zero root), add_assoc, add_neg_cancel, add_zero]
  have hp := congrArg TreeZ.pos hd
  change omegaForwardAvoidBound ρ v = (TreeZ.ofN (Word.depth w)).pos at hp
  rw [omegaOfN_pos] at hp
  have hlt := TreeN.lt_of_lt_of_le (omegaFiniteCutBound_gt_mem ρ S v hv) hw
  rw [hp] at hlt
  exact TreeN.lt_irrefl _ hlt

def OmegaSelectedRationalMeanSquareNull (root : OmegaNode TreeN.zero) (q : TreeN)
    (U : OmegaNode TreeN.zero → QStar) : Prop :=
  ∀ k : TreeN, ∃ N : TreeN, ∀ n, TreeN.PathLE N n →
    omegaSectorCylinderMean q n (fun w =>
      U (omegaSelectedWordNode TreeN.zero root w) *
        U (omegaSelectedWordNode TreeN.zero root w)) ≤ eps k

theorem omegaSelectedRationalUniform_meanSquareNull
    (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
      (∀ v, InL v S → OmegaSelectedDescendant root (omegaSelectedChildIndices b) v) ∧
      ∀ v, OmegaSelectedDescendant root (omegaSelectedChildIndices b) v →
        ¬ InL v S → abs (U v) ≤ eps k) :
    OmegaSelectedRationalMeanSquareNull root (TreeN.succ b) U := by
  intro k
  obtain ⟨S, _, hsmall⟩ := hU k
  let N := omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) S
  refine ⟨N, ?_⟩
  intro n hn
  have hq : (𝟘 : QStar) < natCast (TreeN.succ b) := natCast_pos (TreeN.zero_lt_succ b)
  have he : ∀ w, InL w (omegaSectorWords (TreeN.succ b) n) →
      U (omegaSelectedWordNode TreeN.zero root w) * U (omegaSelectedWordNode TreeN.zero root w) ≤ eps k := by
    intro w hw
    have hout : ¬ InL (omegaSelectedWordNode TreeN.zero root w) S := by
      intro hs
      have h := omegaRegularSectorNode_avoids_after root _ (TreeN.succ b) S hs w ?_
      · exact h rfl
      · rw [omegaSectorWords_depth _ _ _ hw]
        exact hn
    have hs := hsmall _ (omegaRegularSectorNode_selected root b w) hout
    have hs2 := abs_mul_le hs hs
    rw [abs_of_nonneg (nonneg_of_zero_le (mul_self_nonneg _))] at hs2
    have hb := mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
    rw [mul_one] at hb
    exact le_trans hs2 hb
  unfold omegaSectorCylinderMean
  have hsum : omegaWordLevelSum (TreeN.succ b) n (fun w =>
      U (omegaSelectedWordNode TreeN.zero root w) * U (omegaSelectedWordNode TreeN.zero root w)) ≤
      omegaWordLevelSum (TreeN.succ b) n (fun _ => eps (K := QStar) k) := by
    rw [← omegaSectorWords_sum, ← omegaSectorWords_sum]
    exact sumL_le he
  have hh := mul_le_mul_of_nonneg_left (omegaSectorCylinderWeight_nonneg _ hq n) hsum
  rw [omegaWordLevelSum_const] at hh
  unfold omegaSectorCylinderWeight at hh
  rw [← mul_assoc, inv_mul_self (ne_zero_of_pos (omegaCylinderLevelCount_pos _ n hq)), one_mul] at hh
  exact hh

theorem omegaSelectedRationalIntrinsic_meanSquareNull
    (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : OmegaSelectedRationalIntrinsic root (omegaSelectedChildIndices b) U) :
    OmegaSelectedRationalMeanSquareNull root (TreeN.succ b) U :=
  omegaSelectedRationalUniform_meanSquareNull root b U hU.2.2.1

end Rootless
end LocalStar
