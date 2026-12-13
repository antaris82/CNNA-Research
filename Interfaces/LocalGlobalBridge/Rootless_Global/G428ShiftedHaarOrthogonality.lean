import Rootless_Global.G420IntrinsicShiftedHaarMode
import Rootless_Global.G399LocalNullTrace
import Rootless_Global.G342FiniteCoMovingVariations

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaShiftedHaarMode_shell_drop_sum (b n : TreeN) (root : OmegaNode TreeN.zero)
    (B : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    sumL (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n)
      (omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root B)) =
      omegaBalancedShellCurrent b z label hl B n := by
  unfold omegaSectorLevelEdges omegaBalancedShellCurrent
  rw [sumL_bindL, ← omegaSectorWords_sum]
  apply sumL_congr
  intro w _
  rw [sectorSumMap,FinSum.sumC_eq_fold,← sumL_eq_sumList]
  apply sumL_congr
  intro c _
  unfold omegaBalancedCylinderCurrent
  rw [omegaShiftedHaarMode_selected_drop b root B z label hl,
    omegaBalancedSide_selected_edge_drop_exact]

theorem omegaShiftedHaarMode_shell_drop_sum_zero (b n : TreeN) (root : OmegaNode TreeN.zero)
    (B : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => B c.idx) = 𝟘) :
    sumL (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n)
      (omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root B)) = 𝟘 := by
  rw [omegaShiftedHaarMode_shell_drop_sum b n root B z label hl]
  exact omegaBalancedShellCurrent_zero b z label hl B hbal n

theorem omegaSectorFirst_wordOmega_suffix {q : TreeN} (w u : Word (Child q)) (d : Child q) :
    omegaSectorFirst (ArityEmbedding.wordOmega (appL w (d::u))) =
      omegaSectorFirst (ArityEmbedding.wordOmega (d::u)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases w with
    | nil => rfl
    | cons e w => exact ih

theorem omegaShiftedHaarMode_nested_drop (b n : TreeN) (root : OmegaNode TreeN.zero)
    (A : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (u : Word (Child (TreeN.succ b))) (d : Child (TreeN.succ b))
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaSectorLevelEdges TreeN.zero (omegaSelectedWordNode TreeN.zero root (d::u)) (TreeN.succ b) n)) :
    omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) e =
      A (omegaSectorFirst (ArityEmbedding.wordOmega (d::u))) * omegaSectorLevelDrop b (n+Word.depth (d::u)) 𝟙 := by
  obtain ⟨w,c,hw,he⟩ := omegaSectorLevelEdges_member _ _ _ _ e he
  rw [he]
  have h : omegaSelectedPrimitiveEdge TreeN.zero (omegaSelectedWordNode TreeN.zero root (d::u)) w c =
      omegaSelectedPrimitiveEdge TreeN.zero root (appL w (d::u)) c := by
    change (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero root (d::u)) w,c.idx) =
      (omegaSelectedWordNode TreeN.zero root (appL w (d::u)),c.idx)
    rw [omegaSelectedWordNode_appL]
  rw [h,omegaShiftedHaarMode_selected_drop b root A z label hl,WordAlg.depth_appL,hw]
  change A (omegaSectorFirst (ArityEmbedding.wordOmega (appL (c::w) (d::u)))) * _ = _
  rw [omegaSectorFirst_wordOmega_suffix]

theorem omegaShiftedHaarMode_nested_shell_cross_zero (b n : TreeN) (root : OmegaNode TreeN.zero)
    (A B : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (u : Word (Child (TreeN.succ b))) (d : Child (TreeN.succ b))
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => B c.idx) = 𝟘) :
    omegaFiniteCrossEnergy TreeN.zero
      (omegaSectorLevelEdges TreeN.zero (omegaSelectedWordNode TreeN.zero root (d::u)) (TreeN.succ b) n)
      (omegaShiftedHaarMode b root A) (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (d::u)) B) = 𝟘 := by
  let v := omegaSelectedWordNode TreeN.zero root (d::u)
  let F := omegaSectorLevelEdges TreeN.zero v (TreeN.succ b) n
  let a := A (omegaSectorFirst (ArityEmbedding.wordOmega (d::u))) * omegaSectorLevelDrop b (n+Word.depth (d::u)) 𝟙
  change sumL F (fun e => omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) e *
    omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b v B) e) = 𝟘
  have h : sumL F (fun e => omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) e *
    omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b v B) e) =
      sumL F (fun e => a * omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b v B) e) := by
    apply sumL_congr
    intro e he
    rw [omegaShiftedHaarMode_nested_drop b n root A z label hl u d e he]
  rw [h,sumL_mul_left,omegaShiftedHaarMode_shell_drop_sum_zero b n v B z label hl hbal,mul_zero]

theorem omegaShiftedHaarMode_nested_cut_cross_zero (b n : TreeN) (root : OmegaNode TreeN.zero)
    (A B : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (u : Word (Child (TreeN.succ b))) (d : Child (TreeN.succ b))
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => B c.idx) = 𝟘) :
    omegaFiniteCrossEnergy TreeN.zero
      (omegaSectorEdgeCut TreeN.zero (omegaSelectedWordNode TreeN.zero root (d::u)) (TreeN.succ b) n)
      (omegaShiftedHaarMode b root A) (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (d::u)) B) = 𝟘 := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    unfold omegaFiniteCrossEnergy at *
    rw [show omegaSectorEdgeCut TreeN.zero (omegaSelectedWordNode TreeN.zero root (d::u)) (TreeN.succ b) (UnitChild.only :: n) =
      appL (omegaSectorLevelEdges TreeN.zero (omegaSelectedWordNode TreeN.zero root (d::u)) (TreeN.succ b) n)
      (omegaSectorEdgeCut TreeN.zero (omegaSelectedWordNode TreeN.zero root (d::u)) (TreeN.succ b) n) from rfl,sumL_appL,ih]
    have h := omegaShiftedHaarMode_nested_shell_cross_zero b n root A B z label hl u d hbal
    unfold omegaFiniteCrossEnergy at h
    rw [h,zero_add]

theorem omegaShiftedHaarMode_disjoint_cross_zero (b : TreeN) (root v : OmegaNode TreeN.zero)
    (A B : TreeN → QStar) (F : List (OmegaOrientedEdge TreeN.zero))
    (hdis : ∀ x, OmegaInCone TreeN.zero root x → ¬ OmegaInCone TreeN.zero v x) :
    omegaFiniteCrossEnergy TreeN.zero F (omegaShiftedHaarMode b root A) (omegaShiftedHaarMode b v B) = 𝟘 := by
  unfold omegaFiniteCrossEnergy
  apply sumL_eq_zero
  intro e _
  obtain ⟨x,k⟩ := e
  letI : Decidable (OmegaInCone TreeN.zero root x) := omegaConeDecidable root x
  by_cases h : OmegaInCone TreeN.zero root x
  · have hz : omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b v B) (x,k) = 𝟘 := by
      change omegaShiftedHaarMode b v B x + -omegaShiftedHaarMode b v B (omegaStep TreeN.zero x k) = 𝟘
      rw [omegaShiftedHaarMode_exterior b v B x (hdis x h),omegaShiftedHaarMode_outside_children b v B x (hdis x h) k,neg_zero,add_zero]
    rw [hz,mul_zero]
  · have hz : omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) (x,k) = 𝟘 := by
      change omegaShiftedHaarMode b root A x + -omegaShiftedHaarMode b root A (omegaStep TreeN.zero x k) = 𝟘
      rw [omegaShiftedHaarMode_exterior b root A x h,omegaShiftedHaarMode_outside_children b root A x h k,neg_zero,add_zero]
    rw [hz,zero_mul]

end Rootless
end LocalStar
