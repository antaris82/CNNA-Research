import Phase3_0087.FrontierBalance

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "coord" => r164EdgeCoord p
local notation "q" => (TreeN.succ (TreeN.succ b))
local notation "A" => (omegaSelectedChildIndices (TreeN.succ b))
local notation "node" => omegaSelectedWordNode TreeN.zero root
local notation "normal" => (fun w : Word (Child q) => p3boMarkedNormal p (node w) A)
local notation "incoming" => (fun w : Word (Child q) => (omegaParent TreeN.zero (node w),omegaIncoming TreeN.zero (node w)))
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "cut" => p3cgSectorCut root b

theorem p3ck_deep_outside_cut (N : TreeN) (w : Word (Child q))
    (hw : TreeN.PathLE N (Word.depth w)) (c : TreeN) : ¬ InL (node w,c) (cut N) := by
  intro h
  change (node w,c) = e0 ∨ InL (node w,c) (omegaSectorEdgeCut TreeN.zero root q N) at h
  cases h with
  | inl he =>
    have hc := omegaSelectedDescendant_inCone root A (node w) (omegaRegularSectorNode_selected root (TreeN.succ b) w)
    have hp : node w = omegaParent TreeN.zero root := congrArg Prod.fst he
    rw [hp] at hc
    have hn := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
    rw [omegaStep_parent] at hn
    exact hn hc
  | inr he =>
    obtain ⟨u,d,hu,heq⟩ := omegaSectorEdgeCut_member TreeN.zero root q N (node w,c) he
    have hnode : node w = node u := congrArg Prod.fst heq
    have hword := omegaSelectedWordNode_injective TreeN.zero root w u hnode
    rw [← hword] at hu
    exact TreeN.not_lt_of_le hw hu

theorem p3ck_late_incoming_outside_cut (N : TreeN) (w : Word (Child q))
    (hw : TreeN.PathLT N (Word.depth w)) : ¬ InL (incoming w) (cut N) := by
  cases w with
  | nil => exact (TreeN.not_lt_zero N hw).elim
  | cons c w =>
    change TreeN.PathLT N (TreeN.succ (Word.depth w)) at hw
    change ¬ InL (omegaParent TreeN.zero (node (c::w)),omegaIncoming TreeN.zero (node (c::w))) (cut N)
    rw [omegaSelectedWordNode_cons,omegaParent_step,omegaIncoming_step]
    exact p3ck_deep_outside_cut root b N w (TreeN.le_of_lt_succ hw) c.idx

theorem p3ck_cut_pair_at_or_beyond (N : TreeN) (X : H)
    (hX : ∀ f, ¬ InL f (cut N) → coord X f = 𝟘)
    (w : Word (Child q)) (hw : TreeN.PathLE N (Word.depth w)) : E X (normal w) = -coord X (incoming w) := by
  rw [p3bx_marked_pair_formula]
  have hz : SComplex.sumRL (omegaMarkedStarEdges (node w) A) (coord X) = 𝟘 := by
    apply SComplex.sumRL_eq_zero
    intro f hf
    obtain ⟨c,_,he⟩ := inL_mapL_inv hf
    rw [he]
    exact hX (node w,c) (p3ck_deep_outside_cut root b N w hw c)
  rw [hz,add_zero]

theorem p3ck_cut_continuation_annihilator (N : TreeN) (X : H)
    (hX : ∀ f, ¬ InL f (cut N) → coord X f = 𝟘)
    (hi : ∀ w : Word (Child q), TreeN.PathLT (Word.depth w) N → E X (normal w) = 𝟘) :
    P3cgNormalAnnihilator p root b (p3ckFrontierExtension p root b N X) := by
  apply p3ck_frontier_extension_annihilator
  · intro w hw
    have he := (Ground.mem_levelL N w).mp hw
    exact p3ck_cut_pair_at_or_beyond p root b N X hX w (by rw [he]; exact TreeN.le_refl N)
  · intro w hw
    cases TreeN.lt_or_eq_or_gt (Word.depth w) N with
    | inl hl => exact hi w hl
    | inr h =>
      cases h with
      | inl he => exact (hw ((Ground.mem_levelL N w).mpr he)).elim
      | inr hg =>
        rw [p3ck_cut_pair_at_or_beyond p root b N X hX w (TreeN.le_of_lt hg),
          hX (incoming w) (p3ck_late_incoming_outside_cut root b N w hg),neg_zero]

theorem p3ck_tail_supported_in_main (w : Word (Child q)) : P3cgSupported p root b (p3ckFlowTail p (node w) b) := by
  intro f hf
  apply p3ck_tail_off_cut
  intro n hn
  obtain ⟨u,c,_,he⟩ := omegaSectorEdgeCut_member TreeN.zero (node w) q n f hn
  apply hf
  refine Or.inr ⟨TreeN.succ (Word.depth (appL u w)),?_⟩
  rw [he]
  have heq : omegaSelectedPrimitiveEdge TreeN.zero (node w) u c =
      omegaSelectedPrimitiveEdge TreeN.zero root (appL u w) c := by
    unfold omegaSelectedPrimitiveEdge
    rw [omegaSelectedWordNode_appL]
  rw [heq]
  exact omegaSectorEdgeCut_contains TreeN.zero root q _ (appL u w) c (TreeN.lt_succ_self _)

theorem p3ck_cut_continuation_supported (N : TreeN) (X : H)
    (hX : ∀ f, ¬ InL f (cut N) → coord X f = 𝟘) : P3cgSupported p root b (p3ckFrontierExtension p root b N X) := by
  intro f hf
  have hz : coord X f = 𝟘 := by
    apply hX f
    intro h
    apply hf
    change f = e0 ∨ InL f (omegaSectorEdgeCut TreeN.zero root q N) at h
    cases h with
    | inl he => exact Or.inl he
    | inr he => exact Or.inr ⟨N,he⟩
  unfold p3ckFrontierExtension r164EdgeCoord
  rw [omegaHaarCompletion_pair_add_left]
  change coord X f + E (p3ckFrontierTailSum p root b N (fun w => coord X (incoming w))) (r163EdgeUnit p f) = 𝟘
  rw [hz,zero_add]
  unfold p3ckFrontierTailSum
  rw [omegaHaarCompletion_pair_comm p _ (r163EdgeUnit p f),p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro w _
  rw [omegaHaarCompletion_pair_comm p (r163EdgeUnit p f) (p3ckFlowTail p (node w) b)]
  change coord X (incoming w) * coord (p3ckFlowTail p (node w) b) f = 𝟘
  rw [p3ck_tail_supported_in_main p root b w f hf,mul_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ck_deep_outside_cut
#print axioms LocalStar.Rootless.p3ck_late_incoming_outside_cut
#print axioms LocalStar.Rootless.p3ck_cut_pair_at_or_beyond
#print axioms LocalStar.Rootless.p3ck_cut_continuation_annihilator
#print axioms LocalStar.Rootless.p3ck_tail_supported_in_main
#print axioms LocalStar.Rootless.p3ck_cut_continuation_supported
