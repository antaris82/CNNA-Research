import Phase3_0003.NamedProjectionLimit
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G553HaarCompletionRealScaling
import Rootless_Global.G555HaarCompletionExactOrthogonality
import Phase3_0007.SquareSeries
import Phase3_0011.GlobalMatrixUnits
import Phase3_0003.LimitGeometry
import Phase3_0004.ChainGeometry
import Phase3_0006.ChainHilbert
import Phase3_0009.ProperSubspace
import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Rootless_Global.G702HaarResponseRankOne
import Rootless_Global.G598HaarHalfAnglePlane
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G559HaarCommutatorSkew
import Rootless_Global.G556HaarCompletionProjectionGeometry
import ConsolidatedR73.HilbertBridges
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "U" => r249Eta o b (x::ρ)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "Q" => p3dProjector o b (x::ρ)
local notation "Y" => p3dStage o b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "Δ" => omegaHaarCompletion_difference o
local notation "eval" => r181ResponseEval o
local notation "N" => TreeR.ofQ (r249NormSq b (Word.depth (x::ρ)))
local notation "κ" => r249CK b (x::ρ)
local notation "B" => p3kAncestorRankExpr o b x ρ

def p3lResidualCutExpr (n : TreeN) : R181ResponseExpr :=
  .sum .unit (.scale (-𝟙) (.sector (r249Deep o b (b+n) (x::ρ))))

theorem p3l_eval_residual_cut (n : TreeN) (X : H) : eval (p3lResidualCutExpr o b x ρ n) X = Δ X (Q n X) := by
  change omegaHaarCompletion_add o X (S (-𝟙) (Q n X)) = _
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,neg_mul,one_mul]

theorem p3l_residual_cut_selfAdjoint (n : TreeN) : R165SelfAdjoint o (eval (p3lResidualCutExpr o b x ρ n)) := by
  intro X W
  rw [p3l_eval_residual_cut,p3l_eval_residual_cut,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right]
  unfold p3dProjector
  rw [omegaHaarCompletion_reminimize_selfAdjoint]

def p3lResidualRankExpr (n : TreeN) : R181ResponseExpr :=
  .scale N (.product (p3lResidualCutExpr o b x ρ n) (.product B (p3lResidualCutExpr o b x ρ n)))

theorem p3l_eval_residual_rank (n : TreeN) (X : H) :
    eval (p3lResidualRankExpr o b x ρ n) X = r184Outer o (Δ U (Y n)) (Δ U (Y n)) X := by
  let C := eval (p3lResidualCutExpr o b x ρ n)
  have hC : R165SelfAdjoint o C := p3l_residual_cut_selfAdjoint o b x ρ n
  have hU : C U = Δ U (Y n) := p3l_eval_residual_cut o b x ρ n U
  change S N (C (eval B (C X))) = _
  rw [p3k_eval_ancestor_rank,r165SelfAdjoint_scale o C hC,hC X U,hU,omegaHaarCompletion_scale_mul]
  rw [← mul_assoc,mul_comm N κ,r249C_kappa b x ρ,one_mul,omegaHaarCompletion_pair_comm o X] <;> rfl

theorem p3l_residual_tail_orthogonal (n : TreeN) : E (Δ U L) (Δ L (Y n)) = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_right,p3f_residual_pair_limit,p3f_residual_pair_stage,neg_zero,add_zero]

theorem p3l_residual_distance (n : TreeN) : r73HaarSqDist o (Δ U L) (Δ U (Y n)) = TreeR.ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+n)) := by
  have h : Δ (Δ U L) (Δ U (Y n)) = Δ (Y n) L := by
    apply omegaHaarCompletion_pair_ext o
    intro C
    simp only [omegaHaarCompletion_pair_difference_right]
    rw [neg_add,neg_neg,← add_assoc,add_right_comm (E C U) (-E C L) (-E C U),add_neg_cancel,zero_add,add_comm]
  unfold r73HaarSqDist
  rw [h]
  change r73HaarSqDist o (Y n) L = _
  rw [p3g_sqdist_symm]
  exact p3c_arity_limit_exact_tail o b (x::ρ) n

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3lResidualCutExpr
#print axioms LocalStar.Rootless.p3l_eval_residual_cut
#print axioms LocalStar.Rootless.p3l_residual_cut_selfAdjoint
#print axioms LocalStar.Rootless.p3lResidualRankExpr
#print axioms LocalStar.Rootless.p3l_eval_residual_rank
#print axioms LocalStar.Rootless.p3l_residual_tail_orthogonal
#print axioms LocalStar.Rootless.p3l_residual_distance
