import Phase3_0078.RadialProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "e" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "C" => (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p e))
local notation "P" => (omegaHaarCompletion_reminimize p (OmegaHaarAnchorIndex.mk root b))


theorem p3ce_incoming_not_in_cut :
    ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) n) := by
  intro n h
  obtain ⟨w,c,_,he⟩ := omegaSectorEdgeCut_member TreeN.zero root _ n _ h
  have hp : omegaSelectedWordNode TreeN.zero root w = omegaParent TreeN.zero root := (congrArg Prod.fst he).symm
  have hc := omegaSelectedDescendant_inCone root (omegaSelectedChildIndices (TreeN.succ b)) _
    (omegaRegularSectorNode_selected root (TreeN.succ b) w)
  rw [hp] at hc
  have ho := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
  rw [omegaStep_parent] at ho
  exact ho hc


theorem p3ce_reminimize_cone_zero : P C = omegaHaarCompletion_zero p := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  rw [omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_comm p Z (P C),
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_comm p (r163EdgeUnit p e)]
  change -𝟙 * r164EdgeCoord p (P Z) e = 𝟘
  rw [r164EdgeCoord_drop,omegaHaarCompletion_reminimize_omittedEdge_zero p (OmegaHaarAnchorIndex.mk root b) Z e
    (p3ce_incoming_not_in_cut root b),mul_zero]


theorem p3ce_reminimize_ne_residual :
    P C ≠ omegaHaarCompletion_difference p C (p3bzRadialLimit p root b) := by
  intro h
  have hc : r164EdgeCoord p (P C) e = r164EdgeCoord p (omegaHaarCompletion_difference p C (p3bzRadialLimit p root b)) e :=
    congrArg (fun X => r164EdgeCoord p X e) h
  rw [p3ce_reminimize_cone_zero] at hc
  unfold r164EdgeCoord at hc
  rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    r163EdgeUnit_pair_self,mul_one] at hc
  change 𝟘 = -𝟙 + -r164EdgeCoord p (p3bzRadialLimit p root b) e at hc
  rw [p3cb_radial_limit_incoming,← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_neg,← TreeR.ofQ_add] at hc
  have hz : (𝟘 : QStar) = -𝟙 + -(-inv (omegaNoteArity (TreeN.succ b))) := TreeR.ofQ_injective (TreeR.ofQ_zero.symm.trans hc)
  rw [neg_neg] at hz
  have h1 : (𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ b)) = 𝟘 := by
    rw [← neg_neg (𝟙 : QStar),← neg_add,← hz,neg_zero]
  exact omegaNoteArity_branching_den_ne_zero b h1

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ce_incoming_not_in_cut
#print axioms LocalStar.Rootless.p3ce_reminimize_cone_zero
#print axioms LocalStar.Rootless.p3ce_reminimize_ne_residual
