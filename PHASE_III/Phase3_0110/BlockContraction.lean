import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import Rootless_Global.G702HaarResponseRankOne

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3dh_eval_gram (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (c j : Child (r248Arity b)) :
    omegaHaarCompletion_pair o (r249Eval o b w c) (r249Eval o b w j) = TreeR.ofQ (r249Amplitude b c j.idx) :=
  r249_eval_pair o b w j (r249Amplitude b c) (r249_amp_balanced b c)

theorem p3dh_eval_cross (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (c j : Child (r248Arity b)) (h : j ≠ c) :
    omegaHaarCompletion_pair o (r249Eval o b w c) (r249Eval o b w j) = TreeR.ofQ (-inv (r249M b)) := by
  rw [p3dh_eval_gram,r249_amp_other b c j h]

theorem p3dh_block_outer_product (o : OmegaNode TreeN.zero) (b : TreeN) (u w v : R248Word b)
    (i j k l : Child (r248Arity b)) (X : R174Vector o) :
    r184Outer o (r249Eval o b v l) (r249Eval o b w k)
      (r184Outer o (r249Eval o b w j) (r249Eval o b u i) X) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r249Amplitude b k j.idx))
        (r184Outer o (r249Eval o b v l) (r249Eval o b u i) X) := by
  rw [r184Outer_product,p3dh_eval_gram]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dh_eval_gram
#print axioms LocalStar.Rootless.p3dh_eval_cross

#print axioms LocalStar.Rootless.p3dh_block_outer_product
