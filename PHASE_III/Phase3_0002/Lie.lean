import Phase3_0001.MultiPair
import Rootless_Global.G728HaarTwoPlaneFactor
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem p3b_alg_bracket_cert : polyCheck ((((-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))*(PE.var TreeN.zero))+(-(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+(-(((-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))*(PE.var (TreeN.succ TreeN.zero)))+(-(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))) ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var TreeN.zero))))) = true := by decide +kernel
private theorem p3b_alg_bracket (a b c d e f g h : TreeR QStar) : ((((-(e*g))*a)+(-((d*h)*c)))+(-(((-(f*g))*b)+(-((d*h)*c))))) = (g*((f*b)+(-(e*a)))) :=
  polyCheck_sound (ρ := lookup [a,b,c,d,e,f,g,h]) p3b_alg_bracket_cert

private theorem p3b_alg_rank_outer_cert : polyCheck (((-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) ((PE.var TreeN.zero)*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem p3b_alg_rank_outer (k a b c d : TreeR QStar) : (((-(k*a))*b)+((k*c)*d)) = (k*((c*d)+(-(a*b)))) :=
  polyCheck_sound (ρ := lookup [k,a,b,c,d]) p3b_alg_rank_outer_cert

theorem p3b_outer_skew_pair (p : OmegaNode TreeN.zero) (u v C X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p C (r187OuterSkew p u v X) =
      omegaHaarCompletion_pair p v X * omegaHaarCompletion_pair p C u +
      -(omegaHaarCompletion_pair p u X * omegaHaarCompletion_pair p C v) := by
  unfold r187OuterSkew r184Outer
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]

theorem p3b_outer_bracket_common (p : OmegaNode TreeN.zero) (u v w X : OmegaHaarNamedEnergyCompletion p)
    (huv : omegaHaarCompletion_pair p u v = 𝟘) (huw : omegaHaarCompletion_pair p u w = 𝟘) :
    omegaHaarOperatorBracket p (r187OuterSkew p v u) (r187OuterSkew p w u) X =
      omegaHaarCompletion_scale p (omegaHaarCompletion_pair p u u) (r187OuterSkew p w v X) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  have hvu : omegaHaarCompletion_pair p v u = 𝟘 := (omegaHaarCompletion_pair_comm p v u).trans huv
  have hwu : omegaHaarCompletion_pair p w u = 𝟘 := (omegaHaarCompletion_pair_comm p w u).trans huw
  unfold omegaHaarOperatorBracket
  rw [omegaHaarCompletion_pair_difference_right,
    p3b_outer_skew_pair p v u C (r187OuterSkew p w u X),
    p3b_outer_skew_pair p w u C (r187OuterSkew p v u X),
    p3b_outer_skew_pair p w u u X,p3b_outer_skew_pair p w u v X,
    p3b_outer_skew_pair p v u u X,p3b_outer_skew_pair p v u w X,
    omegaHaarCompletion_pair_scale_right,p3b_outer_skew_pair p w v C X,
    omegaHaarCompletion_pair_comm p w v]
  simp only [huv,huw,hvu,hwu,mul_zero,zero_add,neg_zero,add_zero]
  exact p3b_alg_bracket _ _ _ _ _ _ _ _

theorem p3b_rankJ_outer {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex}
    (D : R252RankData o a d) (X : OmegaHaarNamedEnergyCompletion o) :
    r252J D X = omegaHaarCompletion_scale o D.kappa (r187OuterSkew o (r252V D) D.U X) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [r252_J_formula D X]
  change omegaHaarCompletion_pair o C (omegaHaarCompletion_add o
    (omegaHaarCompletion_scale o (-r252CoeffV D X) D.U)
    (omegaHaarCompletion_scale o (r252CoeffU D X) (r252V D))) = _
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,p3b_outer_skew_pair]
  unfold r252CoeffV r252CoeffU
  rw [omegaHaarCompletion_pair_comm o X D.U,omegaHaarCompletion_pair_comm o X (r252V D)]
  exact p3b_alg_rank_outer _ _ _ _ _

theorem p3b_actual_transverse_bracket (o : OmegaNode TreeN.zero) (b d f : TreeN) (π : R248Word b)
    (hd : TreeN.PathLE b d) (hf : TreeN.PathLE b f) (X : OmegaHaarNamedEnergyCompletion o) :
    let U := r249Eta o b π
    let V := omegaHaarAngleTransverse o (r249Deep o b d π) (TreeR.ofQ (r249Lambda b d (Word.depth π))) U
    let W := omegaHaarAngleTransverse o (r249Deep o b f π) (TreeR.ofQ (r249Lambda b f (Word.depth π))) U
    omegaHaarOperatorBracket o (r187OuterSkew o V U) (r187OuterSkew o W U) X =
      omegaHaarCompletion_scale o (TreeR.ofQ (r249NormSq b (Word.depth π))) (r187OuterSkew o W V X) := by
  dsimp only
  rw [← r249_eta_norm o b π]
  apply p3b_outer_bracket_common
  · exact omegaHaarAngleTransverse_orthogonal o (r249Base o b) _ _ _ (r249_eta_angleMode o b d hd π)
  · exact omegaHaarAngleTransverse_orthogonal o (r249Base o b) _ _ _ (r249_eta_angleMode o b f hf π)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3b_outer_skew_pair
#print axioms LocalStar.Rootless.p3b_outer_bracket_common
#print axioms LocalStar.Rootless.p3b_rankJ_outer
#print axioms LocalStar.Rootless.p3b_actual_transverse_bracket
