import Rootless_Global.G274BalancedPrimitiveShell
import Rootless_Global.G258TailApproximationObstruction
import Rootless_Global.G216InfiniteChildEscape

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSelectedZeroChild (b : TreeN) : Child (TreeN.succ (TreeN.succ b)) :=
  ⟨TreeN.zero, TreeN.zero_lt_succ _⟩

def omegaZeroWord (b : TreeN) : TreeN → Word (Child (TreeN.succ (TreeN.succ b)))
  | [] => []
  | _ :: n => omegaSelectedZeroChild b :: omegaZeroWord b n

theorem omegaZeroWord_depth (b n : TreeN) : Word.depth (omegaZeroWord b n) = n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      change TreeN.succ (Word.depth (omegaZeroWord b n)) = TreeN.succ n
      rw [ih]

theorem omegaZeroWord_first (b n : TreeN) :
    omegaSectorFirst (ArityEmbedding.wordOmega (omegaSelectedZeroChild b :: omegaZeroWord b n)) =
      TreeN.zero := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      exact ih

theorem omegaSectorLevelDrop_unit_ne_zero (b n : TreeN) :
    omegaSectorLevelDrop (TreeN.succ b) n 𝟙 ≠ 𝟘 := by
  induction n with
  | nil =>
      change omegaSectorLevelDrop (TreeN.succ b) TreeN.zero 𝟙 ≠ 𝟘
      rw [omegaSectorLevelDrop_decay, one_mul, omegaNoteDecay_succ,
        omegaNoteDecay_zero]
      change inv (omegaNoteArity (TreeN.succ b)) * 𝟙 + -𝟙 ≠ 𝟘
      rw [mul_one]
      intro h
      apply omegaNoteArity_branching_den_ne_zero b
      have hn := congrArg (fun q : QStar => -q) h
      rw [neg_add, neg_neg, neg_zero] at hn
      rw [add_comm]
      exact hn
  | cons c n ih =>
      cases c
      change omegaSectorLevelDrop (TreeN.succ b) (TreeN.succ n) 𝟙 ≠ 𝟘
      rw [omegaSectorLevelDrop_succ]
      exact mul_ne_zero' (inv_ne_zero (omegaNoteArity_ne_zero _)) ih

def omegaDipoleEdgeAt (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (n : TreeN) : OmegaOrientedEdge TreeN.zero :=
  omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl [])
    (omegaZeroWord b n) (omegaSelectedZeroChild b)

theorem omegaDipoleEdgeAt_drop_ne_zero (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (n : TreeN) :
    omegaEdgeDrop TreeN.zero (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
      (omegaDipoleEdgeAt b z label hl n) ≠ 𝟘 := by
  unfold omegaDipoleEdgeAt
  rw [omegaBalancedSide_selected_edge_drop_exact, omegaZeroWord_first,
    omegaSectorDipole_zero, one_mul, omegaZeroWord_depth]
  exact omegaSectorLevelDrop_unit_ne_zero b n

def omegaEdgeSideDepth (e : OmegaOrientedEdge TreeN.zero) : TreeN :=
  match e.1 with
  | .spine _ => TreeN.zero
  | .side _ _ _ w => Word.depth w

theorem omegaWordOmega_depth {b : TreeN} (w : Word (Child b)) :
    Word.depth (ArityEmbedding.wordOmega w) = Word.depth w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change TreeN.succ (Word.depth (ArityEmbedding.wordOmega w)) = TreeN.succ (Word.depth w)
      rw [ih]

theorem omegaDipoleEdgeAt_sideDepth (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (n : TreeN) :
    omegaEdgeSideDepth (omegaDipoleEdgeAt b z label hl n) = n := by
  unfold omegaDipoleEdgeAt omegaSelectedPrimitiveEdge omegaEdgeSideDepth
  rw [omegaSelectedWordNode_side_form]
  change Word.depth (ArityEmbedding.wordOmega (omegaZeroWord b n)) = n
  rw [omegaWordOmega_depth, omegaZeroWord_depth]

theorem omegaDipole_unbounded_gradient_support
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ e, ¬ InL e F ∧
      omegaEdgeDrop TreeN.zero (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) e ≠ 𝟘 := by
  let n := omegaFreshChildLabel (mapL omegaEdgeSideDepth F)
  let e := omegaDipoleEdgeAt b z label hl n
  refine ⟨e, ?_, omegaDipoleEdgeAt_drop_ne_zero b z label hl n⟩
  intro he
  have hm : InL (omegaEdgeSideDepth e) (mapL omegaEdgeSideDepth F) := inL_mapL omegaEdgeSideDepth he
  rw [show omegaEdgeSideDepth e = n from omegaDipoleEdgeAt_sideDepth b z label hl n] at hm
  exact omegaFreshChildLabel_not_mem _ hm

theorem omegaDipole_not_finiteGradient
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    ¬ omegaFiniteGradient TreeN.zero (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) :=
  omegaUnboundedGradientSupport_not_finite _ (omegaDipole_unbounded_gradient_support b z label hl)

theorem omegaDipole_not_finiteFreeResponse
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E : QStar) :
    ¬ OmegaFiniteFreeResponse vs g (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) E :=
  omegaUnboundedGradientSupport_not_freeResponse anchor _
    (omegaDipole_unbounded_gradient_support b z label hl) vs g E

end Rootless
end LocalStar
