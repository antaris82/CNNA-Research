import Phase3_0087.CutFlowContinuation
import Phase3_0086.RealGalerkin

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (p root : OmegaNode TreeN.zero) (b N : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "coord" => r164EdgeCoord p
local notation "q" => (TreeN.succ (TreeN.succ b))
local notation "A" => (omegaSelectedChildIndices (TreeN.succ b))
local notation "node" => omegaSelectedWordNode TreeN.zero root
local notation "normal" => p3ciSectorNormal p root (TreeN.succ b)
local notation "incoming" => (fun w : Word (Child q) => (omegaParent TreeN.zero (node w),omegaIncoming TreeN.zero (node w)))
local notation "B" => FTree.verts (Tfull q N)
local notation "Fcut" => p3cgSectorCut root b (TreeN.succ N)
local notation "Q" => p3cjRealProject p root (TreeN.succ b) N

theorem p3ck_ball_incoming_in_cut (w : Word (Child q)) (hw : InL w B) : InL (incoming w) Fcut := by
  have hd := (Ground.Tfull_mem N w).mp hw
  cases w with
  | nil => exact Or.inl rfl
  | cons c w =>
    change TreeN.PathLE (TreeN.succ (Word.depth w)) N at hd
    change InL (omegaParent TreeN.zero (node (c::w)),omegaIncoming TreeN.zero (node (c::w))) Fcut
    rw [omegaSelectedWordNode_cons,omegaParent_step,omegaIncoming_step]
    exact Or.inr (omegaSectorEdgeCut_contains TreeN.zero root q _ w c
      (TreeN.lt_succ_of_le (TreeN.le_trans (TreeN.le_succ (Word.depth w)) hd)))

theorem p3ck_ball_shell_in_cut (w : Word (Child q)) (hw : InL w B)
    (f : OmegaOrientedEdge TreeN.zero) (hf : InL f (r164MarkedShellEdges (node w) A)) : InL f Fcut := by
  change f = incoming w ∨ InL f (omegaMarkedStarEdges (node w) A) at hf
  cases hf with
  | inl he => rw [he]; exact p3ck_ball_incoming_in_cut root b N w hw
  | inr he =>
    obtain ⟨c,hc,heq⟩ := inL_mapL_inv he
    obtain ⟨d,_,hd⟩ := inL_mapL_inv hc
    rw [heq,hd]
    exact Or.inr (omegaSectorEdgeCut_contains TreeN.zero root q _ w d
      (TreeN.lt_succ_of_le ((Ground.Tfull_mem N w).mp hw)))

theorem p3ck_real_project_cut_supported (X : H) (f : OmegaOrientedEdge TreeN.zero)
    (hf : ¬ InL f Fcut) : coord (Q X) f = 𝟘 := by
  unfold p3cjRealProject r164EdgeCoord
  rw [omegaHaarCompletion_pair_comm p _ (r163EdgeUnit p f),p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro w hw
  rw [omegaHaarCompletion_pair_comm p (r163EdgeUnit p f) (normal w)]
  change p3cjRealCoefficient p root (TreeN.succ b) N X w * coord (normal w) f = 𝟘
  unfold p3ciSectorNormal
  rw [p3bo_marked_normal_coord_out p (node w) A (omegaSelectedChildIndices_nodup (TreeN.succ b)) f
    (fun h => hf (p3ck_ball_shell_in_cut root b N w hw f h)),mul_zero]

def p3ckGalerkinCutResidual (X : H) : H :=
  let U := r164EdgeProjection p Fcut X
  D U (Q U)

local notation "Wcut" => p3ckGalerkinCutResidual p root b N

theorem p3ck_galerkin_cut_residual_supported (X : H) (f : OmegaOrientedEdge TreeN.zero)
    (hf : ¬ InL f Fcut) : coord (Wcut X) f = 𝟘 := by
  unfold p3ckGalerkinCutResidual r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left]
  change coord (r164EdgeProjection p Fcut X) f + -coord (Q (r164EdgeProjection p Fcut X)) f = 𝟘
  rw [p3ck_real_project_cut_supported p root b N _ f hf]
  unfold r164EdgeProjection
  rw [r164EdgeSum_coord_out p Fcut (p3cg_sector_cut_nodup root b (TreeN.succ N)) _ f hf,neg_zero,add_zero]

theorem p3ck_galerkin_cut_residual_balance (X : H) (w : Word (Child q))
    (hw : TreeN.PathLT (Word.depth w) (TreeN.succ N)) : E (Wcut X) (normal w) = 𝟘 := by
  let U := r164EdgeProjection p Fcut X
  have hm := (Ground.Tfull_mem N w).mpr (TreeN.le_of_lt_succ hw)
  have he := p3cj_real_project_row p root (TreeN.succ b) N U w hm
  change E (D U (Q U)) (normal w) = 𝟘
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm p U (normal w),
    omegaHaarCompletion_pair_comm p (Q U) (normal w),he,add_neg_cancel]

def p3ckGalerkinCutFlow (X : H) : H := p3ckFrontierExtension p root b (TreeN.succ N) (Wcut X)

theorem p3ck_galerkin_cut_flow_annihilator (X : H) : P3cgNormalAnnihilator p root b (p3ckGalerkinCutFlow p root b N X) := by
  unfold p3ckGalerkinCutFlow
  apply p3ck_cut_continuation_annihilator
  · exact p3ck_galerkin_cut_residual_supported p root b N X
  · exact p3ck_galerkin_cut_residual_balance p root b N X

theorem p3ck_galerkin_cut_flow_supported (X : H) : P3cgSupported p root b (p3ckGalerkinCutFlow p root b N X) := by
  unfold p3ckGalerkinCutFlow
  exact p3ck_cut_continuation_supported p root b _ _ (p3ck_galerkin_cut_residual_supported p root b N X)

local notation "anchor" => OmegaHaarAnchorIndex.mk root b
local notation "P" => omegaHaarCompletion_reminimize p anchor
local notation "R" => D (S (-𝟙) (r163EdgeUnit p (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root))) (p3bzRadialLimit p root b)

theorem p3ck_galerkin_cut_flow_orthogonal (X : H) (hP : P X = omegaHaarCompletion_zero p)
    (hR : E X R = 𝟘) : E X (p3ckGalerkinCutFlow p root b N X) = 𝟘 := by
  let Y := p3ckGalerkinCutFlow p root b N X
  have hy : Y = omegaHaarCompletion_add p (P Y) (S (p3cgRadialCoeff p root b Y) R) :=
    p3cg_annihilator_split p root b Y (p3ck_galerkin_cut_flow_supported p root b N X)
      (p3ck_galerkin_cut_flow_annihilator p root b N X)
  change E X Y = 𝟘
  calc
    E X Y = E X (omegaHaarCompletion_add p (P Y) (S (p3cgRadialCoeff p root b Y) R)) := congrArg (E X) hy
    _ = 𝟘 := by
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ← omegaHaarCompletion_reminimize_selfAdjoint p anchor X Y,hP,omegaHaarCompletion_pair_zero_left,hR,mul_zero,add_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ck_ball_incoming_in_cut
#print axioms LocalStar.Rootless.p3ck_ball_shell_in_cut
#print axioms LocalStar.Rootless.p3ck_real_project_cut_supported
#print axioms LocalStar.Rootless.p3ckGalerkinCutResidual
#print axioms LocalStar.Rootless.p3ck_galerkin_cut_residual_supported
#print axioms LocalStar.Rootless.p3ck_galerkin_cut_residual_balance
#print axioms LocalStar.Rootless.p3ckGalerkinCutFlow
#print axioms LocalStar.Rootless.p3ck_galerkin_cut_flow_annihilator
#print axioms LocalStar.Rootless.p3ck_galerkin_cut_flow_supported
#print axioms LocalStar.Rootless.p3ck_galerkin_cut_flow_orthogonal
