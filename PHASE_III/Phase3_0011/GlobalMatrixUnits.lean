import Phase3_0011.ResponseExpressions
import Phase3_0010.OrthogonalComponent
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import RESEARCH_R247_GLOBAL_ORDER.R247_CompressionAlgebra
import Phase3_0002.ArityChain
import Phase3_0004.ChainGeometry
import Phase3_0006.ChainHilbert
import Phase3_0007.ChainCoordinates
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpace
import Phase3_0009.PairMasks
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G553HaarCompletionRealScaling
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G555HaarCompletionExactOrthogonality
import Rootless_Global.G557HaarCompletionModuleLaws
import Rootless_Global.G559HaarCommutatorSkew
import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Rootless_Global.G702HaarResponseRankOne

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "U" => r249Eta o b (x::ρ)
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "s" => p3fUnitScale b (x::ρ)
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "S" => omegaHaarCompletion_scale o
local notation "E" => omegaHaarCompletion_pair o
local notation "F" => p3kBirthProjection o b x ρ
local notation "eval" => r181ResponseEval o
local notation "a" => r249Base o b
local notation "d" => r249Deep o b (TreeN.succ b) (x::ρ)
local notation "N" => TreeR.ofQ (r249NormSq b (Word.depth (x::ρ)))
local notation "κ" => r249CK b (x::ρ)
local notation "γ" => r249CN b (TreeN.succ b) (x::ρ)

def p3kAngleExpr : R181ResponseExpr := .product (.sector a) (.product (.sector d) (.sector a))

def p3kAncestorRankExpr : R181ResponseExpr :=
  .sum (.scale 𝟘 .unit) (.sum (.scale γ (p3kAngleExpr o b x ρ))
    (.scale (-γ) (.product (p3kAngleExpr o b x ρ) (p3kAngleExpr o b x ρ))))

theorem p3k_eval_ancestor_rank (X : H) : eval (p3kAncestorRankExpr o b x ρ) X = S (κ * E X U) U := by
  change r247Emid o a d (r249CL b (TreeN.succ b) (x::ρ)) γ X = _
  exact r249C_path_rank_one o b (TreeN.succ b) (TreeN.lt_succ_self b) x ρ X

theorem p3k_birth_selfAdjoint (i : TreeN) (X Y : H) : E (F i X) Y = E X (F i Y) := by
  unfold p3kBirthProjection p3dProjector
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]

def p3kGlobalMatrixExpr (j i : TreeN) : R181ResponseExpr :=
  .scale (s j) (.scale (s i) (.scale N (.product (p3kBirthExpr o b x ρ j)
    (.product (p3kAncestorRankExpr o b x ρ) (p3kBirthExpr o b x ρ i)))))

theorem p3k_eval_global_matrix (j i : TreeN) (X : H) : eval (p3kGlobalMatrixExpr o b x ρ j i) X = r184Outer o (e j) (e i) X := by
  change S (s j) (S (s i) (S N (eval (p3kBirthExpr o b x ρ j) (eval (p3kAncestorRankExpr o b x ρ) (eval (p3kBirthExpr o b x ρ i) X))))) = _
  rw [p3k_eval_birth,p3k_eval_birth,p3k_eval_ancestor_rank,p3k_birth_selfAdjoint,p3k_birth_on_ancestor,
    p3k_birth_scale,p3k_birth_on_ancestor]
  rw [omegaHaarCompletion_scale_mul o (D j) N (κ * E X (D i)),← mul_assoc N κ (E X (D i)),mul_comm N κ,r249C_kappa b x ρ,one_mul]
  rw [omegaHaarCompletion_pair_comm o X (D i),omegaHaarCompletion_scale_mul o (D j) (s i) (E (D i) X)]
  have he : E (e i) X = s i * E (D i) X := omegaHaarCompletion_pair_scale_left o (D i) X (s i)
  rw [← he,omegaHaarCompletion_scale_mul]
  unfold r184Outer
  change S (s j * E (e i) X) (D j) = S (E (e i) X) (S (s j) (D j))
  rw [omegaHaarCompletion_scale_mul,mul_comm (s j)]

theorem p3k_global_matrix_realized (j i : TreeN) (A : V) : eval (p3kGlobalMatrixExpr o b x ρ j i) (R A) = R (p3kPairMatrixUnit o b x ρ j i A) := by
  rw [p3k_eval_global_matrix,p3k_matrix_outer]

theorem p3k_global_matrix_component (j i : TreeN) (X : H) (A : V) (h : ∀ l, c A l = E (e l) X) :
    eval (p3kGlobalMatrixExpr o b x ρ j i) X = eval (p3kGlobalMatrixExpr o b x ρ j i) (R A) := by
  rw [p3k_eval_global_matrix,p3k_eval_global_matrix]
  unfold r184Outer
  exact congrArg (fun r => S r (e j)) (h i).symm

def p3kGlobalRowExpr (i : TreeN) : R181ResponseExpr :=
  if (p3gPairAddress i).2 then p3kGlobalMatrixExpr o b x ρ i (p3gTwice (p3gPairAddress i).1)
  else .scale (-𝟙) (p3kGlobalMatrixExpr o b x ρ i (TreeN.succ (p3gTwice (p3gPairAddress i).1)))

theorem p3k_global_row_realized (i : TreeN) (A : V) : eval (p3kGlobalRowExpr o b x ρ i) (R A) = eval (p3kRowExpr o b x ρ i) (R A) := by
  unfold p3kGlobalRowExpr p3kRowExpr
  cases h : (p3gPairAddress i).2 with
  | false =>
    change S (-𝟙) (eval (p3kGlobalMatrixExpr o b x ρ i _) (R A)) = S (-𝟙) (eval (p3kMatrixExpr o b x ρ i _) (R A))
    rw [p3k_global_matrix_realized,p3k_eval_matrix_realize]
  | true =>
    change eval (p3kGlobalMatrixExpr o b x ρ i _) (R A) = eval (p3kMatrixExpr o b x ρ i _) (R A)
    rw [p3k_global_matrix_realized,p3k_eval_matrix_realize]

theorem p3k_global_row_component (i : TreeN) (X : H) (A : V) (h : ∀ l, c A l = E (e l) X) :
    eval (p3kGlobalRowExpr o b x ρ i) X = eval (p3kGlobalRowExpr o b x ρ i) (R A) := by
  unfold p3kGlobalRowExpr
  cases h' : (p3gPairAddress i).2 with
  | false =>
    change S (-𝟙) (eval (p3kGlobalMatrixExpr o b x ρ i _) X) = S (-𝟙) (eval (p3kGlobalMatrixExpr o b x ρ i _) (R A))
    rw [p3k_global_matrix_component o b x ρ i _ X A h]
  | true =>
    change eval (p3kGlobalMatrixExpr o b x ρ i _) X = eval (p3kGlobalMatrixExpr o b x ρ i _) (R A)
    exact p3k_global_matrix_component o b x ρ i _ X A h

def p3kGlobalRowSumExpr : List TreeN → R181ResponseExpr
  | [] => .scale 𝟘 .unit
  | i::I => .sum (p3kGlobalRowExpr o b x ρ i) (p3kGlobalRowSumExpr I)

theorem p3k_global_sum_realized (I : List TreeN) (A : V) : eval (p3kGlobalRowSumExpr o b x ρ I) (R A) = eval (p3kRowSumExpr o b x ρ I) (R A) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    change omegaHaarCompletion_add o (eval (p3kGlobalRowExpr o b x ρ i) (R A)) (eval (p3kGlobalRowSumExpr o b x ρ I) (R A)) =
      omegaHaarCompletion_add o (eval (p3kRowExpr o b x ρ i) (R A)) (eval (p3kRowSumExpr o b x ρ I) (R A))
    rw [p3k_global_row_realized,ih]

theorem p3k_global_sum_component (I : List TreeN) (X : H) (A : V) (h : ∀ l, c A l = E (e l) X) :
    eval (p3kGlobalRowSumExpr o b x ρ I) X = eval (p3kGlobalRowSumExpr o b x ρ I) (R A) := by
  induction I with
  | nil =>
    change S 𝟘 X = S 𝟘 (R A)
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero]
  | cons i I ih =>
    change omegaHaarCompletion_add o (eval (p3kGlobalRowExpr o b x ρ i) X) (eval (p3kGlobalRowSumExpr o b x ρ I) X) =
      omegaHaarCompletion_add o (eval (p3kGlobalRowExpr o b x ρ i) (R A)) (eval (p3kGlobalRowSumExpr o b x ρ I) (R A))
    rw [p3k_global_row_component o b x ρ i X A h,ih]

def p3kGlobalJExpr (n : TreeN) : R181ResponseExpr := p3kGlobalRowSumExpr o b x ρ (p3gPrefix (p3gTwice n))

theorem p3k_global_J_component (X : H) (A : V) (h : ∀ l, c A l = E (e l) X) :
    OmegaHaarCompletionConverges o (fun n => eval (p3kGlobalJExpr o b x ρ n) X) (R (J A)) := by
  have he : (fun n => eval (p3kGlobalJExpr o b x ρ n) X) = fun n => eval (p3kJExpr o b x ρ n) (R A) := by
    funext n
    unfold p3kGlobalJExpr p3kJExpr
    exact (p3k_global_sum_component o b x ρ _ X A h).trans (p3k_global_sum_realized o b x ρ _ A)
  rw [he]
  exact p3k_response_expr_J_strong o b x ρ A

theorem p3k_global_J_of_tail (X : H) (μ : TreeN → TreeN) (h : p3jCoefficientTail o b x ρ X μ) :
    ∃ A : V, (∀ l, c A l = E (e l) X) ∧ OmegaHaarCompletionConverges o (fun n => eval (p3kGlobalJExpr o b x ρ n) X) (R (J A)) := by
  obtain ⟨A,hA⟩ := p3j_component_exists o b x ρ X μ h
  exact ⟨A,hA,p3k_global_J_component o b x ρ X A hA⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3kAngleExpr
#print axioms LocalStar.Rootless.p3kAncestorRankExpr
#print axioms LocalStar.Rootless.p3k_eval_ancestor_rank
#print axioms LocalStar.Rootless.p3k_birth_selfAdjoint
#print axioms LocalStar.Rootless.p3kGlobalMatrixExpr
#print axioms LocalStar.Rootless.p3k_eval_global_matrix
#print axioms LocalStar.Rootless.p3k_global_matrix_realized
#print axioms LocalStar.Rootless.p3k_global_matrix_component
#print axioms LocalStar.Rootless.p3kGlobalRowExpr
#print axioms LocalStar.Rootless.p3k_global_row_realized
#print axioms LocalStar.Rootless.p3k_global_row_component
#print axioms LocalStar.Rootless.p3kGlobalRowSumExpr
#print axioms LocalStar.Rootless.p3k_global_sum_realized
#print axioms LocalStar.Rootless.p3k_global_sum_component
#print axioms LocalStar.Rootless.p3kGlobalJExpr
#print axioms LocalStar.Rootless.p3k_global_J_component
#print axioms LocalStar.Rootless.p3k_global_J_of_tail
