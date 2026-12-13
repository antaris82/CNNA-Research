import Phase3_0012.ResidualRank
import Phase3_0011.GlobalMatrixUnits
import Phase3_0007.OuterNorm
import ConsolidatedR61.HaarCauchySchwarz
import ConsolidatedR73.HilbertBridges
import Rootless_Global.G598HaarHalfAnglePlane
import Phase3_0006.ChainHilbert
import Rootless_Global.G702HaarResponseRankOne
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G559HaarCommutatorSkew
import Rootless_Global.G556HaarCompletionProjectionGeometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "Δ" => omegaHaarCompletion_difference o
local notation "A₊" => omegaHaarCompletion_add o
local notation "O" => r184Outer o

theorem p3n_outer_energy (u v X : H) : E (O u v X) (O u v X) = (E v X * E v X) * E u u := by
  unfold r184Outer
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc]

theorem p3n_outer_bound (u v X : H) : E (O u v X) (O u v X) ≤ (E u u * E v v) * E X X := by
  rw [p3n_outer_energy]
  have h := r61C_haarPair_cauchySchwarz o v X
  have hh := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_pair_nonneg o u) h
  rw [mul_comm (E u u) (E v X * E v X),← mul_assoc] at hh
  exact hh

theorem p3n_outer_difference_left (u w v X : H) : Δ (O u v X) (O w v X) = O (Δ u w) v X := by
  unfold r184Outer
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]

theorem p3n_outer_difference_right (u v w X : H) : Δ (O u v X) (O u w X) = O u (Δ v w) X := by
  unfold r184Outer
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_left,right_distrib,neg_mul]

end

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "U" => r249Eta o b (x::ρ)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "Y" => p3dStage o b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "Δ" => omegaHaarCompletion_difference o
local notation "eval" => r181ResponseEval o
local notation "N" => TreeR.ofQ (r249NormSq b (Word.depth (x::ρ)))
local notation "κ" => r249CK b (x::ρ)
local notation "B" => p3kAncestorRankExpr o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "s" => p3fUnitScale b (x::ρ)
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "Z" => Δ U L
local notation "β" => (fun n => TreeR.ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+n)))

def p3nResidualToBirth (n i : TreeN) : R181ResponseExpr :=
  .scale (s i) (.scale N (.product (p3kBirthExpr o b x ρ i) (.product B (p3lResidualCutExpr o b x ρ n))))

def p3nBirthToResidual (n i : TreeN) : R181ResponseExpr :=
  .scale (s i) (.scale N (.product (p3lResidualCutExpr o b x ρ n) (.product B (p3kBirthExpr o b x ρ i))))

theorem p3n_eval_residual_to_birth (n i : TreeN) (X : H) :
    eval (p3nResidualToBirth o b x ρ n i) X = r184Outer o (e i) (Δ U (Y n)) X := by
  let C := eval (p3lResidualCutExpr o b x ρ n)
  have hC : R165SelfAdjoint o C := p3l_residual_cut_selfAdjoint o b x ρ n
  have hU : C U = Δ U (Y n) := p3l_eval_residual_cut o b x ρ n U
  change S (s i) (S N (eval (p3kBirthExpr o b x ρ i) (eval B (C X)))) = _
  rw [p3k_eval_birth,p3k_eval_ancestor_rank,hC X U,hU,p3k_birth_scale,p3k_birth_on_ancestor,omegaHaarCompletion_scale_mul]
  rw [omegaHaarCompletion_scale_mul,mul_assoc,← mul_assoc N κ,mul_comm N κ,r249C_kappa b x ρ,one_mul,omegaHaarCompletion_pair_comm o X]
  unfold r184Outer p3fUnitIncrement
  rw [omegaHaarCompletion_scale_mul,mul_comm (s i)]

theorem p3n_eval_birth_to_residual (n i : TreeN) (X : H) :
    eval (p3nBirthToResidual o b x ρ n i) X = r184Outer o (Δ U (Y n)) (e i) X := by
  let C := eval (p3lResidualCutExpr o b x ρ n)
  have hC : R165SelfAdjoint o C := p3l_residual_cut_selfAdjoint o b x ρ n
  have hU : C U = Δ U (Y n) := p3l_eval_residual_cut o b x ρ n U
  change S (s i) (S N (C (eval B (eval (p3kBirthExpr o b x ρ i) X)))) = _
  rw [p3k_eval_birth,p3k_eval_ancestor_rank,p3k_birth_selfAdjoint,p3k_birth_on_ancestor,r165SelfAdjoint_scale o C hC,hU,omegaHaarCompletion_scale_mul]
  rw [omegaHaarCompletion_scale_mul,mul_assoc,← mul_assoc N κ,mul_comm N κ,r249C_kappa b x ρ,one_mul,omegaHaarCompletion_pair_comm o X]
  unfold r184Outer p3fUnitIncrement
  rw [omegaHaarCompletion_pair_scale_left]

theorem p3n_residual_to_birth_error (n i : TreeN) (X : H) :
    r73HaarSqDist o (r184Outer o (e i) Z X) (eval (p3nResidualToBirth o b x ρ n i) X) ≤ β n * E X X := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,p3n_eval_residual_to_birth,p3n_outer_difference_right]
  have h := p3n_outer_bound o (e i) (Δ Z (Δ U (Y n))) X
  rw [p3f_unit_increment_self,one_mul] at h
  change E (r184Outer o (e i) (Δ Z (Δ U (Y n))) X) (r184Outer o (e i) (Δ Z (Δ U (Y n))) X) ≤ _ at h
  have ht := p3l_residual_distance o b x ρ n
  unfold r73HaarSqDist at ht
  rw [← omegaHaarCompletion_pair_self] at ht
  rw [ht] at h
  exact h

theorem p3n_birth_to_residual_error (n i : TreeN) (X : H) :
    r73HaarSqDist o (r184Outer o Z (e i) X) (eval (p3nBirthToResidual o b x ρ n i) X) ≤ β n * E X X := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,p3n_eval_birth_to_residual,p3n_outer_difference_left]
  have h := p3n_outer_bound o (Δ Z (Δ U (Y n))) (e i) X
  rw [p3f_unit_increment_self,mul_one] at h
  have ht := p3l_residual_distance o b x ρ n
  unfold r73HaarSqDist at ht
  rw [← omegaHaarCompletion_pair_self] at ht
  rw [ht] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3n_outer_energy
#print axioms LocalStar.Rootless.p3n_outer_bound
#print axioms LocalStar.Rootless.p3n_outer_difference_left
#print axioms LocalStar.Rootless.p3n_outer_difference_right
#print axioms LocalStar.Rootless.p3nResidualToBirth
#print axioms LocalStar.Rootless.p3nBirthToResidual
#print axioms LocalStar.Rootless.p3n_eval_residual_to_birth
#print axioms LocalStar.Rootless.p3n_eval_birth_to_residual
#print axioms LocalStar.Rootless.p3n_residual_to_birth_error
#print axioms LocalStar.Rootless.p3n_birth_to_residual_error
