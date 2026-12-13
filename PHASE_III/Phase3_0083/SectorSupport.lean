import Phase3_0082.SectorFlowCharacterization

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (root : OmegaNode TreeN.zero) (b : TreeN)
local notation "j" => (TreeN.succ b)
local notation "q" => (TreeN.succ j)
local notation "A" => (omegaSelectedChildIndices j)
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "cut" => (omegaSectorEdgeCut TreeN.zero root q)

def P3cgSectorEdge (e : OmegaOrientedEdge TreeN.zero) : Prop :=
  e = e0 ∨ ∃ n, InL e (cut n)

theorem p3cg_selected_outgoing_cut (v : OmegaNode TreeN.zero) (c : TreeN)
    (hv : OmegaSelectedDescendant root A v) (hc : InL c A) : ∃ n, InL (v,c) (cut n) := by
  obtain ⟨w,hw⟩ := omegaRegularSectorNode_selected_image root j v hv
  obtain ⟨d,_,hd⟩ := inL_mapL_inv hc
  refine ⟨TreeN.succ (Word.depth w),?_⟩
  rw [← hw,hd]
  exact omegaSectorEdgeCut_contains TreeN.zero root q _ w d (TreeN.lt_succ_self _)

theorem p3cg_cut_endpoints (e : OmegaOrientedEdge TreeN.zero) (n : TreeN) (he : InL e (cut n)) :
    OmegaSelectedDescendant root A e.1 ∧ OmegaSelectedDescendant root A (omegaStep TreeN.zero e.1 e.2) := by
  obtain ⟨w,c,_,rfl⟩ := omegaSectorEdgeCut_member TreeN.zero root q n e he
  exact ⟨omegaRegularSectorNode_selected root j w,OmegaSelectedDescendant.child
    (omegaRegularSectorNode_selected root j w) c.idx (inL_mapL Child.idx (Child.mem_enum q c))⟩

theorem p3cg_selected_incoming_support (v : OmegaNode TreeN.zero) (hv : OmegaSelectedDescendant root A v) :
    P3cgSectorEdge root b (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) := by
  obtain ⟨w,hw⟩ := omegaRegularSectorNode_selected_image root j v hv
  rw [← hw]
  cases w with
  | nil => exact Or.inl rfl
  | cons c w =>
    rw [omegaSelectedWordNode_cons,omegaParent_step,omegaIncoming_step]
    exact Or.inr ⟨TreeN.succ (Word.depth w),omegaSectorEdgeCut_contains TreeN.zero root q _ w c (TreeN.lt_succ_self _)⟩

theorem p3cg_normal_support (v : OmegaNode TreeN.zero) (hv : OmegaSelectedDescendant root A v)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (r164MarkedShellEdges v A)) : P3cgSectorEdge root b e := by
  change e = (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) ∨ InL e (omegaMarkedStarEdges v A) at he
  cases he with
  | inl h => rw [h]; exact p3cg_selected_incoming_support root b v hv
  | inr h =>
    obtain ⟨c,hc,heq⟩ := inL_mapL_inv h
    rw [heq]
    exact Or.inr (p3cg_selected_outgoing_cut root b v c hv hc)

theorem p3cg_selected_decision (v : OmegaNode TreeN.zero) :
    OmegaSelectedDescendant root A v ∨ ¬ OmegaSelectedDescendant root A v := by
  let e : OmegaOrientedEdge TreeN.zero := (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)
  by_cases he : e = e0
  · have hh := congrArg (fun f : OmegaOrientedEdge TreeN.zero => omegaStep TreeN.zero f.1 f.2) he
    change omegaStep TreeN.zero (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v) =
      omegaStep TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) at hh
    rw [omegaStep_parent,omegaStep_parent] at hh
    rw [hh]
    exact Or.inl OmegaSelectedDescendant.origin
  · let N := TreeN.succ (Word.depth (omegaModeRelativeWord root e.1))
    cases hm : memB e (cut N) with
    | true =>
      have h := (p3cg_cut_endpoints root b e N ((memB_iff e (cut N)).mp hm)).2
      change OmegaSelectedDescendant root A (omegaStep TreeN.zero (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v)) at h
      rw [omegaStep_parent] at h
      exact Or.inl h
    | false =>
      refine Or.inr (fun hv => ?_)
      cases p3cg_selected_incoming_support root b v hv with
      | inl h => exact he h
      | inr h =>
        obtain ⟨n,hn⟩ := h
        exact (memB_false_iff e (cut N)).mp hm (p3cf_cut_canonical_bound root b e n hn)

end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "A" => (omegaSelectedChildIndices (TreeN.succ b))
local notation "E" => omegaHaarCompletion_pair p
local notation "coord" => r164EdgeCoord p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "C" => (S (-𝟙) (r163EdgeUnit p (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)))
local notation "L" => (p3bzRadialLimit p root b)
local notation "R" => (D C L)

def P3cgSupported (X : H) : Prop := ∀ e, ¬ P3cgSectorEdge root b e → coord X e = 𝟘

theorem p3cg_closed_supported (X : H) (hX : P3ccSectorClosure p root A X) : P3cgSupported p root b X := by
  obtain ⟨ms,hm,hl⟩ := hX
  intro e he
  rw [show coord X e = E (r163EdgeUnit p e) X from omegaHaarCompletion_pair_comm p X _]
  apply p3f_pair_zero_of_strong_limit p _ X _ hl
  intro n
  unfold p3cbMovesVector
  rw [p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro m hi
  skip
  rw [omegaHaarCompletion_pair_comm p (r163EdgeUnit p e), (hm n m hi).2]
  change TreeR.ofQ m.amount * coord (p3boMarkedNormal p m.vertex A) e = 𝟘
  rw [p3bo_marked_normal_coord_out p m.vertex A (omegaSelectedChildIndices_nodup _) e
    (fun h => he (p3cg_normal_support root b m.vertex (hm n m hi).1 e h)),mul_zero]

theorem p3cg_cone_supported : P3cgSupported p root b C := by
  intro e he
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_scale_left,r163EdgeUnit_pair_distinct p _ e (fun h => he (Or.inl h)),mul_zero]

theorem p3cg_residual_supported : P3cgSupported p root b R := by
  intro e he
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left]
  change coord C e + -coord L e = 𝟘
  rw [p3cg_cone_supported p root b e he,
    p3cg_closed_supported p root b L (p3cc_radial_in_sector p root b) e he,neg_zero,add_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.P3cgSectorEdge
#print axioms LocalStar.Rootless.p3cg_selected_outgoing_cut
#print axioms LocalStar.Rootless.p3cg_cut_endpoints
#print axioms LocalStar.Rootless.p3cg_selected_incoming_support
#print axioms LocalStar.Rootless.p3cg_normal_support
#print axioms LocalStar.Rootless.p3cg_selected_decision
#print axioms LocalStar.Rootless.P3cgSupported
#print axioms LocalStar.Rootless.p3cg_closed_supported
#print axioms LocalStar.Rootless.p3cg_cone_supported
#print axioms LocalStar.Rootless.p3cg_residual_supported
