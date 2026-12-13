import Phase3_0077.RadialCapacity
import Phase3_0074.FixedMarking
import Phase3_0006.ChainHilbert
import Phase3_0014.ResidualNorm

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "j" => (TreeN.succ b)
local notation "q" => (omegaNoteArity j)
local notation "r" => (inv q)
local notation "P" => (omegaGeometricVariationProfile j)
local notation "V" => (fun H => omegaRadialVariation root j H P)
local notation "X" => (p3bxRadialVector p root j)
local notation "L" => (p3bzRadialLimit p root b)
local notation "e" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "C" => (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p e))
local notation "D" => (omegaHaarCompletion_difference p)
local notation "R" => (D C L)
local notation "E" => (omegaHaarCompletion_pair p)
local notation "coord" => (r164EdgeCoord p)
local notation "node" => (omegaSelectedWordNode TreeN.zero root)
local notation "cs" => (omegaSelectedChildIndices j)

private theorem limitCoord (f : OmegaOrientedEdge TreeN.zero) (a : QStar) (N : TreeN)
    (h : ∀ H, TreeN.PathLE N H → coord (X H) f = TreeR.ofQ a) :
    coord L f = TreeR.ofQ a := by
  have hc := omegaPinnedRealStrongConverges_edgewise _ _ (p3bz_radial_limit_converges p root b) f
  have he : (fun H => omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (X H)).potential f) =
      fun H => coord (X H) f := funext (fun H => (r164EdgeCoord_drop p (X H) f).symm)
  rw [he,← r164EdgeCoord_drop p L f] at hc
  exact TreeR.limit_unique hc (p3f_converges_of_eventual_eq _ (fun _ => TreeR.ofQ a) _ N h (omegaRealConverges_constant _))

private theorem stageIncoming (H : TreeN) : coord (X H) e = TreeR.ofQ (-r) := by
  rw [p3bx_radial_vector_coordinate]
  have hv := (omegaFiniteCoMoving_intrinsic_iff root cs (omegaSelectedChildIndices_nodup j) (V H)).mp
    (omegaRadialVariation_valid root j H P)
  have ho := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
  rw [omegaStep_parent] at ho
  have hp := hv.1 _ ho
  have hr : V H root = P TreeN.zero := omegaRadialVariation_selected_value root j H P [] (TreeN.zero_le H)
  change TreeR.ofQ (V H (omegaParent TreeN.zero root) +
    -V H (omegaStep TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root))) = _
  rw [omegaStep_parent,hp,hr,omegaGeometricVariationProfile_zero,zero_add]

theorem p3cb_radial_limit_incoming : coord L e = TreeR.ofQ (-r) :=
  limitCoord p root b e (-r) TreeN.zero (fun H _ => stageIncoming p root b H)

theorem p3cb_radial_limit_selected (w : Word (Child (TreeN.succ j))) (a : Child (TreeN.succ j)) :
    coord L (omegaSelectedPrimitiveEdge TreeN.zero root w a) = TreeR.ofQ (P (Word.depth w) * (𝟙 + -r)) := by
  apply limitCoord p root b _ _ (TreeN.succ (Word.depth w))
  intro H hH
  rw [p3bx_radial_vector_coordinate,omegaRadialVariation_selected_drop]
  unfold omegaRadialTruncatedProfile
  rw [ite_eq_left (TreeN.le_trans (TreeN.le_succ (Word.depth w)) hH),ite_eq_left hH,omegaGeometricVariation_drop]

private theorem selected_ne_incoming (w : Word (Child (TreeN.succ j))) (a : Child (TreeN.succ j)) :
    omegaSelectedPrimitiveEdge TreeN.zero root w a ≠ e := by
  intro h
  have hp : node w = omegaParent TreeN.zero root := congrArg Prod.fst h
  have hc := omegaSelectedDescendant_inCone root cs _ (omegaRegularSectorNode_selected root j w)
  rw [hp] at hc
  have ho := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
  rw [omegaStep_parent] at ho
  exact ho hc

private theorem residualIncoming : coord R e = TreeR.ofQ (-(𝟙 + -r)) := by
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,r163EdgeUnit_pair_self,mul_one]
  change -𝟙 + -coord L e = _
  rw [p3cb_radial_limit_incoming,TreeR.ofQ_neg,neg_neg,TreeR.ofQ_neg,TreeR.ofQ_add,TreeR.ofQ_one,TreeR.ofQ_neg,neg_add,neg_neg]

private theorem residualSelected (w : Word (Child (TreeN.succ j))) (a : Child (TreeN.succ j)) :
    coord R (omegaSelectedPrimitiveEdge TreeN.zero root w a) = TreeR.ofQ (-(P (Word.depth w)*(𝟙 + -r))) := by
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    r163EdgeUnit_pair_distinct p e _ (selected_ne_incoming root b w a),mul_zero,zero_add]
  change -coord L _ = _
  rw [p3cb_radial_limit_selected,TreeR.ofQ_neg]

private theorem outgoingSum (w : Word (Child (TreeN.succ j))) :
    SComplex.sumRL (omegaMarkedStarEdges (node w) cs) (coord R) =
      TreeR.ofQ (q * -(P (Word.depth w)*(𝟙 + -r))) := by
  unfold omegaMarkedStarEdges
  rw [SComplex.sumRL_mapL]
  rw [SComplex.sumRL_congr (g := fun _ => TreeR.ofQ (-(P (Word.depth w)*(𝟙 + -r)))) cs (fun i hi => by
    obtain ⟨a,_,he⟩ := inL_mapL_inv hi
    rw [he]
    exact residualSelected p root b w a)]
  rw [SComplex.sumRL_ofQ,omegaSelectedChildIndices_sum,LocalStar.sumC_const] <;>
    rfl

private theorem arityCancel (a : QStar) : q*(r*a) = a := by
  rw [← mul_assoc,LocalStar.mul_inv_self (omegaNoteArity_ne_zero j),one_mul]

theorem p3cb_radial_residual_word_normal (w : Word (Child (TreeN.succ j))) :
    E R (p3boMarkedNormal p (node w) cs) = 𝟘 := by
  rw [p3bx_marked_pair_formula,outgoingSum p root b w]
  cases w with
  | nil =>
    change -coord R e + TreeR.ofQ (q * -(P TreeN.zero * (𝟙 + -r))) = 𝟘
    rw [residualIncoming,omegaGeometricVariationProfile_zero,mul_neg,arityCancel b,← TreeR.ofQ_neg,neg_neg,← TreeR.ofQ_add,add_neg_cancel,TreeR.ofQ_zero]
  | cons a w =>
    have he : (omegaParent TreeN.zero (node (a::w)),omegaIncoming TreeN.zero (node (a::w))) =
        omegaSelectedPrimitiveEdge TreeN.zero root w a := by
      rw [omegaSelectedWordNode_cons,omegaParent_step,omegaIncoming_step] <;> rfl
    rw [he,residualSelected]
    change -TreeR.ofQ (-(P (Word.depth w)*(𝟙 + -r))) +
      TreeR.ofQ (q * -(P (TreeN.succ (Word.depth w))*(𝟙 + -r))) = 𝟘
    rw [omegaGeometricVariationProfile_succ,mul_neg,mul_assoc r,arityCancel b,← TreeR.ofQ_neg,neg_neg,← TreeR.ofQ_add,add_neg_cancel,TreeR.ofQ_zero]

theorem p3cb_radial_residual_selected_normal (v : OmegaNode TreeN.zero)
    (hv : OmegaSelectedDescendant root cs v) : E R (p3boMarkedNormal p v cs) = 𝟘 := by
  obtain ⟨w,hw⟩ := omegaRegularSectorNode_selected_image root j v hv
  rw [← hw]
  exact p3cb_radial_residual_word_normal p root b w

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cb_radial_limit_incoming
#print axioms LocalStar.Rootless.p3cb_radial_limit_selected
#print axioms LocalStar.Rootless.p3cb_radial_residual_word_normal
#print axioms LocalStar.Rootless.p3cb_radial_residual_selected_normal
