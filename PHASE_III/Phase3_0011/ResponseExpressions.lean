import Phase3_0011.ResponseComplexClosure
import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Rootless_Global.G702HaarResponseRankOne
import Rootless_Global.G728HaarTwoPlaneFactor
import Phase3_0002.Lie
import Phase3_0006.ComplexLie
import Phase3_0004.ChainGeometry
import Phase3_0006.ChainHilbert
import Phase3_0007.ChainCoordinates
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Phase3_0009.PairMasks
import Phase3_0009.ProjectionLimits
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G551HaarCompletionReminimization
import Rootless_Global.G553HaarCompletionRealScaling
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G557HaarCompletionModuleLaws
import Rootless_Global.G559HaarCommutatorSkew
import Rootless_Global.G567HaarSkewOperatorBracket

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "s" => p3fUnitScale b (x::ρ)
local notation "Q" => p3dProjector o b (x::ρ)
local notation "S" => omegaHaarCompletion_scale o
local notation "A₊" => omegaHaarCompletion_add o
local notation "A₋" => omegaHaarCompletion_neg o
local notation "E" => omegaHaarCompletion_pair o
local notation "eval" => r181ResponseEval o
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "c" => p3iPairCoefficient o b x ρ
local notation "M" => p3kPairMatrixUnit o b x ρ

def p3kBirthExpr (n : TreeN) : R181ResponseExpr :=
  .sum (.sector (r249Deep o b (b+TreeN.succ n) (x::ρ))) (.scale (-𝟙) (.sector (r249Deep o b (b+n) (x::ρ))))

theorem p3k_eval_birth (n : TreeN) (X : H) : eval (p3kBirthExpr o b x ρ n) X = p3kBirthProjection o b x ρ n X := by
  change A₊ (Q (TreeN.succ n) X) (S (-𝟙) (Q n X)) = omegaHaarCompletion_difference o (Q (TreeN.succ n) X) (Q n X)
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,neg_mul,one_mul]

def p3kMatrixExpr (j i : TreeN) : R181ResponseExpr :=
  .scale (s j) (.scale (s i * TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
    (.scale (TreeR.ofQ (inv (p3kLambdaGap b x ρ i)))
      (.product (p3kBirthExpr o b x ρ j) (.product (.sector (r249Base o b)) (p3kBirthExpr o b x ρ i)))))

theorem p3k_eval_matrix (j i : TreeN) (X : H) : eval (p3kMatrixExpr o b x ρ j i) X = p3kNormalizedMatrixUnit o b x ρ j i X := by
  change S (s j) (S (s i * TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
    (S (TreeR.ofQ (inv (p3kLambdaGap b x ρ i))) (eval (p3kBirthExpr o b x ρ j)
      (omegaHaarCompletion_reminimize o (r249Base o b) (eval (p3kBirthExpr o b x ρ i) X))))) = _
  rw [p3k_eval_birth,p3k_eval_birth] <;> rfl

theorem p3k_eval_matrix_realize (j i : TreeN) (A : V) : eval (p3kMatrixExpr o b x ρ j i) (R A) = R (M j i A) := by
  rw [p3k_eval_matrix]
  exact (p3k_pair_matrix_unit_response o b x ρ j i A).symm

theorem p3k_matrix_outer (j i : TreeN) (A : V) : R (M j i A) = r184Outer o (e j) (e i) (R A) := by
  unfold p3kPairMatrixUnit r184Outer
  rw [p3h_pair_realize_scale,p3i_pair_unit_realize] <;> rfl

theorem p3k_skew_outer (j i : TreeN) (A : V) : R (p3kPairSkew o b x ρ j i A) = r187OuterSkew o (e j) (e i) (R A) := by
  unfold p3kPairSkew r187OuterSkew omegaHaarCompletion_difference
  rw [p3h_pair_realize_add,p3h_pair_realize_neg,p3k_matrix_outer,p3k_matrix_outer]

def p3kSkewExpr (j i : TreeN) : R181ResponseExpr :=
  .sum (p3kMatrixExpr o b x ρ j i) (.scale (-𝟙) (p3kMatrixExpr o b x ρ i j))

theorem p3k_eval_skew (j i : TreeN) (A : V) : eval (p3kSkewExpr o b x ρ j i) (R A) = R (p3kPairSkew o b x ρ j i A) := by
  change A₊ (eval (p3kMatrixExpr o b x ρ j i) (R A)) (S (-𝟙) (eval (p3kMatrixExpr o b x ρ i j) (R A))) = _
  rw [p3k_eval_matrix_realize,p3k_eval_matrix_realize]
  unfold p3kPairSkew
  rw [p3h_pair_realize_add,p3h_pair_realize_neg]
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,neg_mul,one_mul]

theorem p3k_actual_skew_bracket (i j k : TreeN) (hij : i ≠ j) (hik : i ≠ k) (A : V) :
    omegaHaarOperatorBracket o (eval (p3kSkewExpr o b x ρ j i)) (eval (p3kSkewExpr o b x ρ k i)) (R A) =
      eval (p3kSkewExpr o b x ρ k j) (R A) := by
  have h (a d : TreeN) (B : V) : eval (p3kSkewExpr o b x ρ a d) (R B) = r187OuterSkew o (e a) (e d) (R B) :=
    (p3k_eval_skew o b x ρ a d B).trans (p3k_skew_outer o b x ρ a d B)
  unfold omegaHaarOperatorBracket
  rw [p3k_eval_skew o b x ρ k i A,p3k_eval_skew o b x ρ j i A,
    h j i (p3kPairSkew o b x ρ k i A),h k i (p3kPairSkew o b x ρ j i A),
    p3k_skew_outer,p3k_skew_outer,h k j A]
  exact p3f_unit_increment_bracket o b x ρ i j k hij hik (R A)

def p3kRowExpr (i : TreeN) : R181ResponseExpr :=
  if (p3gPairAddress i).2 then p3kMatrixExpr o b x ρ i (p3gTwice (p3gPairAddress i).1)
  else .scale (-𝟙) (p3kMatrixExpr o b x ρ i (TreeN.succ (p3gTwice (p3gPairAddress i).1)))

theorem p3k_eval_row (i : TreeN) (A : V) : eval (p3kRowExpr o b x ρ i) (R A) = R (p3kPairRow o b x ρ i A) := by
  unfold p3kRowExpr p3kPairRow
  cases h : (p3gPairAddress i).2 with
  | false =>
    change S (-𝟙) (eval (p3kMatrixExpr o b x ρ i (TreeN.succ (p3gTwice (p3gPairAddress i).1))) (R A)) =
      R (p3hPairNeg o b x ρ (M i (TreeN.succ (p3gTwice (p3gPairAddress i).1)) A))
    rw [p3k_eval_matrix_realize,p3h_pair_realize_neg]
    apply omegaHaarCompletion_pair_ext o
    intro Z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,neg_mul,one_mul]
  | true =>
    change eval (p3kMatrixExpr o b x ρ i (p3gTwice (p3gPairAddress i).1)) (R A) = R (M i (p3gTwice (p3gPairAddress i).1) A)
    exact p3k_eval_matrix_realize o b x ρ _ _ A

def p3kRowSumExpr : List TreeN → R181ResponseExpr
  | [] => .scale 𝟘 .unit
  | i::F => .sum (p3kRowExpr o b x ρ i) (p3kRowSumExpr F)

theorem p3k_eval_row_sum (F : List TreeN) (A : V) : eval (p3kRowSumExpr o b x ρ F) (R A) = R (p3kPairRowSum o b x ρ A F) := by
  induction F with
  | nil =>
    change S 𝟘 (R A) = R (p3hPairZero o b x ρ)
    rw [omegaHaarCompletion_scale_zero,p3h_pair_realize_zero]
  | cons i F ih =>
    change A₊ (eval (p3kRowExpr o b x ρ i) (R A)) (eval (p3kRowSumExpr o b x ρ F) (R A)) =
      R (p3hPairAdd o b x ρ (p3kPairRow o b x ρ i A) (p3kPairRowSum o b x ρ A F))
    rw [p3k_eval_row,ih,p3h_pair_realize_add]

def p3kJExpr (n : TreeN) : R181ResponseExpr := p3kRowSumExpr o b x ρ (p3gPrefix (p3gTwice n))

theorem p3k_eval_J_expr (n : TreeN) (A : V) : eval (p3kJExpr o b x ρ n) (R A) = R (p3iPairJTruncated o b x ρ n A) := by
  unfold p3kJExpr
  rw [p3k_eval_row_sum]
  exact congrArg R (p3k_response_J_finite_eq o b x ρ n A)

theorem p3k_response_expr_J_strong (A : V) : OmegaHaarCompletionConverges o (fun n => eval (p3kJExpr o b x ρ n) (R A)) (R (J A)) := by
  have h : (fun n => eval (p3kJExpr o b x ρ n) (R A)) = fun n => R (p3iPairJTruncated o b x ρ n A) :=
    funext (fun n => p3k_eval_J_expr o b x ρ n A)
  rw [h]
  exact p3i_J_truncated_converges o b x ρ A

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3kBirthExpr
#print axioms LocalStar.Rootless.p3k_eval_birth
#print axioms LocalStar.Rootless.p3kMatrixExpr
#print axioms LocalStar.Rootless.p3k_eval_matrix
#print axioms LocalStar.Rootless.p3k_eval_matrix_realize
#print axioms LocalStar.Rootless.p3k_matrix_outer
#print axioms LocalStar.Rootless.p3k_skew_outer
#print axioms LocalStar.Rootless.p3kSkewExpr
#print axioms LocalStar.Rootless.p3k_eval_skew
#print axioms LocalStar.Rootless.p3k_actual_skew_bracket
#print axioms LocalStar.Rootless.p3kRowExpr
#print axioms LocalStar.Rootless.p3k_eval_row
#print axioms LocalStar.Rootless.p3kRowSumExpr
#print axioms LocalStar.Rootless.p3k_eval_row_sum
#print axioms LocalStar.Rootless.p3kJExpr
#print axioms LocalStar.Rootless.p3k_eval_J_expr
#print axioms LocalStar.Rootless.p3k_response_expr_J_strong
