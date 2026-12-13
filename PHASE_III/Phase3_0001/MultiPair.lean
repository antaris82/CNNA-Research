import LocalStar.PolyIdentity
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem p3_alg_gram_cert : polyCheck ((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-(((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))))) (((PE.var TreeN.zero)+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem p3_alg_gram (l m e : TreeR QStar) : (((l*e)+(-(m*(l*e))))+(-((l*(m*e))+(-(l*(m*e)))))) = ((l+(-(l*m)))*e) :=
  polyCheck_sound (ρ := lookup [l,m,e]) p3_alg_gram_cert

private theorem p3_alg_increment_cert : polyCheck ((((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+(-(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))) (((PE.var (TreeN.succ TreeN.zero))+(-(PE.var TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem p3_alg_increment (l m e : TreeR QStar) : (((m*e)+(-(l*e)))+(-((l*e)+(-(l*e))))) = ((m+(-l))*e) :=
  polyCheck_sound (ρ := lookup [l,m,e]) p3_alg_increment_cert

theorem p3_nested_mode_gram (p : OmegaNode TreeN.zero) (a d f : OmegaHaarAnchorIndex)
    (hn : OmegaHaarAnchorLE d f) (l m : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (hl : OmegaHaarAngleMode p a d l U) (hm : OmegaHaarAngleMode p a f m U) :
    omegaHaarCompletion_pair p (omegaHaarAngleTransverse p d l U) (omegaHaarAngleTransverse p f m U) =
      (l + -(l*m))*omegaHaarCompletion_pair p U U := by
  have hd := omegaHaarAngleMode_pair_projector p a d l U hl
  have hf := omegaHaarAngleMode_pair_projector p a f m U hm
  have hc : omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p d U) (omegaHaarCompletion_reminimize p f U) =
      l*omegaHaarCompletion_pair p U U := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_nested_down p d f hn,hd]
  unfold omegaHaarAngleTransverse
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p (omegaHaarCompletion_reminimize p d U) U,hc,hd,hf]
  exact p3_alg_gram _ _ _

theorem p3_nested_mode_increment_energy (p : OmegaNode TreeN.zero) (a d f : OmegaHaarAnchorIndex)
    (hn : OmegaHaarAnchorLE d f) (l m : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (hl : OmegaHaarAngleMode p a d l U) (hm : OmegaHaarAngleMode p a f m U) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p f U)
      (omegaHaarCompletion_reminimize p d U)) = (m + -l)*omegaHaarCompletion_pair p U U := by
  have hd := omegaHaarAngleMode_pair_projector p a d l U hl
  have hf := omegaHaarAngleMode_pair_projector p a f m U hm
  have hc : omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p d U) (omegaHaarCompletion_reminimize p f U) =
      l*omegaHaarCompletion_pair p U U := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_nested_down p d f hn,hd]
  have he (g : OmegaHaarAnchorIndex) : omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p g U)
      (omegaHaarCompletion_reminimize p g U) = omegaHaarCompletion_pair p U (omegaHaarCompletion_reminimize p g U) := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_comm p (omegaHaarCompletion_reminimize p f U) (omegaHaarCompletion_reminimize p d U),
    he f,he d,hc,hd,hf]
  exact p3_alg_increment _ _ _

theorem p3_same_path_anchor_nested (o : OmegaNode TreeN.zero) (b d f : TreeN) (π : R248Word b)
    (h : TreeN.PathLE d f) : OmegaHaarAnchorLE (r249Deep o b d π) (r249Deep o b f π) :=
  ⟨h,OmegaSelectedWordReach.origin⟩

theorem p3_actual_path_gram (o : OmegaNode TreeN.zero) (b d f : TreeN) (π : R248Word b)
    (hd : TreeN.PathLE b d) (hf : TreeN.PathLE b f) (hn : TreeN.PathLE d f) :
    omegaHaarCompletion_pair o
      (omegaHaarAngleTransverse o (r249Deep o b d π) (TreeR.ofQ (r249Lambda b d (Word.depth π))) (r249Eta o b π))
      (omegaHaarAngleTransverse o (r249Deep o b f π) (TreeR.ofQ (r249Lambda b f (Word.depth π))) (r249Eta o b π)) =
    TreeR.ofQ ((r249Lambda b d (Word.depth π) + -(r249Lambda b d (Word.depth π)*r249Lambda b f (Word.depth π)))*r249NormSq b (Word.depth π)) := by
  rw [p3_nested_mode_gram o (r249Base o b) _ _ (p3_same_path_anchor_nested o b d f π hn) _ _ _
    (r249_eta_angleMode o b d hd π) (r249_eta_angleMode o b f hf π),r249_eta_norm,
    ← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul]

theorem p3_nested_increment_orthogonal (p : OmegaNode TreeN.zero) (a d f g : OmegaHaarAnchorIndex)
    (had : OmegaHaarAnchorLE a d) (hdf : OmegaHaarAnchorLE d f) (hfg : OmegaHaarAnchorLE f g)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p
      (omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p d U) (omegaHaarCompletion_reminimize p a U))
      (omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p g U) (omegaHaarCompletion_reminimize p f U)) = 𝟘 := by
  have hz (x y : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE x y) :
      omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p x U) (omegaHaarCompletion_reminimize p y U) =
        omegaHaarCompletion_pair p U (omegaHaarCompletion_reminimize p x U) := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_nested_down p x y h]
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    hz d g (omegaHaarAnchorLE_trans d f g hdf hfg),hz d f hdf,
    hz a g (omegaHaarAnchorLE_trans a d g had (omegaHaarAnchorLE_trans d f g hdf hfg)),
    hz a f (omegaHaarAnchorLE_trans a d f had hdf),add_neg_cancel,add_neg_cancel,neg_zero,zero_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3_nested_mode_gram
#print axioms LocalStar.Rootless.p3_nested_mode_increment_energy
#print axioms LocalStar.Rootless.p3_same_path_anchor_nested
#print axioms LocalStar.Rootless.p3_actual_path_gram
#print axioms LocalStar.Rootless.p3_nested_increment_orthogonal
