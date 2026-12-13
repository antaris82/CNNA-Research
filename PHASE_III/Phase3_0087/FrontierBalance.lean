import Phase3_0087.FrontierFlow

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "coord" => r164EdgeCoord p
local notation "q" => (TreeN.succ (TreeN.succ b))
local notation "A" => (omegaSelectedChildIndices (TreeN.succ b))
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "I" => r163EdgeUnit p e0
local notation "W" => p3ckUnitFlow p root b
local notation "T" => p3ckFlowTail p root b
local notation "normal" => (fun v => p3boMarkedNormal p v A)

theorem p3ck_tail_root_pair : E T (normal root) = 𝟙 := by
  have hw : E W (normal root) = 𝟘 := p3ck_unit_flow_annihilator p root b root OmegaSelectedDescendant.origin
  have hi : coord (normal root) e0 = -𝟙 := by
    rw [p3bo_marked_normal_coord_in p root A (omegaSelectedChildIndices_nodup (TreeN.succ b)) e0 (Or.inl rfl),
      r164MarkedShellSign,ite_eq_left rfl]
  unfold p3ckFlowTail
  rw [omegaHaarCompletion_pair_difference_left,hw,omegaHaarCompletion_pair_comm p I (normal root)]
  change 𝟘 + -coord (normal root) e0 = 𝟙
  rw [hi,neg_neg,zero_add]

theorem p3ck_tail_descendant_pair (v : OmegaNode TreeN.zero)
    (hv : OmegaSelectedDescendant root A v) (hne : v ≠ root) : E T (normal v) = 𝟘 := by
  have hc := omegaSelectedDescendant_inCone root A v hv
  have he : ¬ InL e0 (r164MarkedShellEdges v A) := by
    intro h
    change e0 = (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) ∨ InL e0 (omegaMarkedStarEdges v A) at h
    cases h with
    | inl he =>
      have hh := congrArg (fun f : OmegaOrientedEdge TreeN.zero => omegaStep TreeN.zero f.1 f.2) he
      change omegaStep TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) =
        omegaStep TreeN.zero (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v) at hh
      rw [omegaStep_parent,omegaStep_parent] at hh
      exact hne hh.symm
    | inr he =>
      obtain ⟨c,_,heq⟩ := inL_mapL_inv he
      have hp : omegaParent TreeN.zero root = v := congrArg Prod.fst heq
      have hn := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
      rw [omegaStep_parent] at hn
      rw [← hp] at hc
      exact hn hc
  have hi := p3bo_marked_normal_coord_out p v A (omegaSelectedChildIndices_nodup (TreeN.succ b)) e0 he
  have hw : E W (normal v) = 𝟘 := p3ck_unit_flow_annihilator p root b v hv
  unfold p3ckFlowTail
  rw [omegaHaarCompletion_pair_difference_left,hw,omegaHaarCompletion_pair_comm p I (normal v)]
  change 𝟘 + -coord (normal v) e0 = 𝟘
  rw [hi,neg_zero,zero_add]

theorem p3ck_tail_outside_pair (v : OmegaNode TreeN.zero)
    (hv : ¬ OmegaInCone TreeN.zero root v) : E T (normal v) = 𝟘 := by
  rw [p3bx_marked_pair_formula]
  have hi : ¬ OmegaInCone TreeN.zero root (omegaParent TreeN.zero v) := by
    intro h
    apply hv
    have hs := omega_inCone_step TreeN.zero root (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v) h
    rw [omegaStep_parent] at hs
    exact hs
  rw [p3ck_tail_off_cone p root b (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) hi,neg_zero,zero_add]
  apply SComplex.sumRL_eq_zero
  intro f hf
  obtain ⟨c,_,heq⟩ := inL_mapL_inv hf
  rw [heq]
  exact p3ck_tail_off_cone p root b (v,c) hv

end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "coord" => r164EdgeCoord p
local notation "q" => (TreeN.succ (TreeN.succ b))
local notation "A" => (omegaSelectedChildIndices (TreeN.succ b))
local notation "node" => omegaSelectedWordNode TreeN.zero root
local notation "tail" => (fun w : Word (Child q) => p3ckFlowTail p (node w) b)
local notation "normal" => (fun w : Word (Child q) => p3boMarkedNormal p (node w) A)
local notation "incoming" => (fun w : Word (Child q) => (omegaParent TreeN.zero (node w),omegaIncoming TreeN.zero (node w)))

theorem p3ck_tail_word_pair (w u : Word (Child q)) : E (tail w) (normal u) = TreeR.ofQ (pt w u) := by
  by_cases hu : u = w
  · subst u
    rw [pt_self,TreeR.ofQ_one]
    exact p3ck_tail_root_pair p (node w) b
  · rw [pt_ne hu,TreeR.ofQ_zero]
    letI : Decidable (OmegaInCone TreeN.zero (node w) (node u)) := omegaConeDecidable (node w) (node u)
    by_cases hc : OmegaInCone TreeN.zero (node w) (node u)
    · apply p3ck_tail_descendant_pair
      · obtain ⟨t,ht⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root w u).mp hc
        rw [ht,omegaSelectedWordNode_appL]
        exact omegaRegularSectorNode_selected (node w) (TreeN.succ b) t
      · exact fun h => hu (omegaSelectedWordNode_injective TreeN.zero root u w h)
    · exact p3ck_tail_outside_pair p (node w) b (node u) hc

theorem p3ck_frontier_sum_normal (N : TreeN) (a : Word (Child q) → TreeR QStar) (u : Word (Child q)) :
    E (p3ckFrontierTailSum p root b N a) (normal u) =
      SComplex.sumRL (Ground.levelL q N) (fun w => TreeR.ofQ (pt u w) * a w) := by
  unfold p3ckFrontierTailSum
  rw [omegaHaarCompletion_pair_comm p _ (normal u),p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_congr
  intro w _
  rw [omegaHaarCompletion_pair_comm p (normal u) (tail w),p3ck_tail_word_pair,pt_comm,mul_comm]

theorem p3ck_frontier_sum_normal_mem (N : TreeN) (a : Word (Child q) → TreeR QStar) (u : Word (Child q))
    (hu : InL u (Ground.levelL q N)) : E (p3ckFrontierTailSum p root b N a) (normal u) = a u := by
  rw [p3ck_frontier_sum_normal]
  exact SComplex.sumRL_pt_mem (Ground.nodup_levelL N) hu a

theorem p3ck_frontier_sum_normal_out (N : TreeN) (a : Word (Child q) → TreeR QStar) (u : Word (Child q))
    (hu : ¬ InL u (Ground.levelL q N)) : E (p3ckFrontierTailSum p root b N a) (normal u) = 𝟘 := by
  rw [p3ck_frontier_sum_normal]
  apply SComplex.sumRL_eq_zero
  intro w hw
  rw [pt_ne (show w ≠ u from fun h => hu (h ▸ hw)),TreeR.ofQ_zero,zero_mul]

theorem p3ck_frontier_extension_annihilator (N : TreeN) (X : H)
    (hin : ∀ u, InL u (Ground.levelL q N) → E X (normal u) = -coord X (incoming u))
    (hout : ∀ u, ¬ InL u (Ground.levelL q N) → E X (normal u) = 𝟘) :
    P3cgNormalAnnihilator p root b (p3ckFrontierExtension p root b N X) := by
  intro v hv
  obtain ⟨u,hu⟩ := omegaRegularSectorNode_selected_image root (TreeN.succ b) v hv
  rw [← hu]
  change E (p3ckFrontierExtension p root b N X) (normal u) = 𝟘
  unfold p3ckFrontierExtension
  rw [omegaHaarCompletion_pair_add_left]
  cases hm : memB u (Ground.levelL q N) with
  | true =>
    have h := (memB_iff u (Ground.levelL q N)).mp hm
    rw [hin u h,p3ck_frontier_sum_normal_mem p root b N _ u h,neg_add_cancel]
  | false =>
    have h := (memB_false_iff u (Ground.levelL q N)).mp hm
    rw [hout u h,p3ck_frontier_sum_normal_out p root b N _ u h,add_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ck_tail_root_pair
#print axioms LocalStar.Rootless.p3ck_tail_descendant_pair
#print axioms LocalStar.Rootless.p3ck_tail_outside_pair
#print axioms LocalStar.Rootless.p3ck_tail_word_pair
#print axioms LocalStar.Rootless.p3ck_frontier_sum_normal
#print axioms LocalStar.Rootless.p3ck_frontier_sum_normal_mem
#print axioms LocalStar.Rootless.p3ck_frontier_sum_normal_out
#print axioms LocalStar.Rootless.p3ck_frontier_extension_annihilator
