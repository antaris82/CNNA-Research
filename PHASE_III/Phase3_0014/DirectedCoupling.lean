import Phase3_0011.GlobalMatrixUnits
import Phase3_0011.ResponseExpressions
import Phase3_0011.ResponseCoupling
import Phase3_0006.ChainHilbert
import Phase3_0002.Lie
import Phase3_0002.Arity
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import TreeAnalysis.CauchyOps
import TreeAnalysis.DyadicPrecision
import Rootless_Global.G702HaarResponseRankOne
import Rootless_Global.G728HaarTwoPlaneFactor
import Rootless_Global.G559HaarCommutatorSkew
import Rootless_Global.G554HaarCompletionScalarPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import TreeAnalysis.RealOrderApartness

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "U" => r249Eta o b (x::ρ)
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "F" => p3kBirthProjection o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "eval" => r181ResponseEval o
local notation "N" => TreeR.ofQ (r249NormSq b (Word.depth (x::ρ)))
local notation "κ" => r249CK b (x::ρ)
local notation "B" => p3kAncestorRankExpr o b x ρ

def p3nRawCouplingExpr (j i : TreeN) : R181ResponseExpr :=
  .scale N (.product (p3kBirthExpr o b x ρ j) (.product B (p3kBirthExpr o b x ρ i)))

theorem p3n_raw_coupling (j i : TreeN) (X : H) : eval (p3nRawCouplingExpr o b x ρ j i) X = r184Outer o (D j) (D i) X := by
  change S N (eval (p3kBirthExpr o b x ρ j) (eval B (eval (p3kBirthExpr o b x ρ i) X))) = _
  rw [p3k_eval_birth,p3k_eval_birth,p3k_eval_ancestor_rank,p3k_birth_selfAdjoint,p3k_birth_on_ancestor,
    p3k_birth_scale,p3k_birth_on_ancestor]
  rw [omegaHaarCompletion_scale_mul o (D j) N (κ * E X (D i)),← mul_assoc N κ (E X (D i)),mul_comm N κ,r249C_kappa b x ρ,one_mul]
  rw [omegaHaarCompletion_pair_comm o X (D i)] <;> rfl

def p3nDirectedExpr (i j : TreeN) : R181ResponseExpr :=
  .sum (p3nRawCouplingExpr o b x ρ j i) (.scale (-𝟙) (p3nRawCouplingExpr o b x ρ i j))

theorem p3n_directed_expr (i j : TreeN) (X : H) : eval (p3nDirectedExpr o b x ρ i j) X = r187OuterSkew o (D j) (D i) X := by
  change omegaHaarCompletion_add o (eval (p3nRawCouplingExpr o b x ρ j i) X) (S (-𝟙) (eval (p3nRawCouplingExpr o b x ρ i j) X)) = _
  rw [p3n_raw_coupling,p3n_raw_coupling]
  unfold r187OuterSkew
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,neg_mul,one_mul]

theorem p3n_directed_forward_energy (i j : TreeN) (h : TreeN.PathLT i j) :
    E (D j) (eval (p3nDirectedExpr o b x ρ i j) (D i)) =
      TreeR.ofQ (p3fIncrementQ b (x::ρ) i * p3fIncrementQ b (x::ρ) j) := by
  rw [p3n_directed_expr,p3b_outer_skew_pair]
  have hz := p3b_path_increment_pair_zero o b (x::ρ) i j h
  have hz' : E (D j) (D i) = 𝟘 := (omegaHaarCompletion_pair_comm o _ _).trans hz
  rw [hz',mul_zero,neg_zero,add_zero,p3f_increment_pair_rational,p3f_increment_pair_rational,← TreeR.ofQ_mul]

theorem p3n_directed_forward_pos (i j : TreeN) (h : TreeN.PathLT i j) :
    (𝟘 : TreeR QStar) < E (D j) (eval (p3nDirectedExpr o b x ρ i j) (D i)) := by
  rw [p3n_directed_forward_energy o b x ρ i j h,← TreeR.ofQ_zero]
  exact TreeR.ofQ_lt_ofQ (TOField.mul_pos (p3f_incrementQ_pos b x ρ i) (p3f_incrementQ_pos b x ρ j))

theorem p3n_directed_reverse_energy (i j : TreeN) (h : TreeN.PathLT i j) :
    E (D i) (eval (p3nDirectedExpr o b x ρ i j) (D j)) =
      -TreeR.ofQ (p3fIncrementQ b (x::ρ) i * p3fIncrementQ b (x::ρ) j) := by
  rw [p3n_directed_expr,p3b_outer_skew_pair,p3b_path_increment_pair_zero o b (x::ρ) i j h,zero_mul,zero_add,
    p3f_increment_pair_rational,p3f_increment_pair_rational, mul_comm (TreeR.ofQ (p3fIncrementQ b (x::ρ) j)),← TreeR.ofQ_mul]

theorem p3n_increment_product_formula (b₀ : TreeN) (π : R248Word b₀) (n : TreeN) :
    p3fIncrementQ b₀ π n = (p3bArityCoefficient b₀ (Word.depth π) *
      (inv (r249M (b₀+n)) * inv (r249M (b₀+TreeN.succ n)))) * r249NormSq b₀ (Word.depth π) := by
  have hd : r249M (b₀+TreeN.succ n) + -r249M (b₀+n) = 𝟙 := by
    rw [TreeN.add_succ]
    change (𝟙 + r249M (b₀+n)) + -r249M (b₀+n) = 𝟙
    rw [add_assoc,add_neg_cancel,add_zero]
  unfold p3fIncrementQ
  rw [p3b_lambda_difference,TOField.inv_sub_inv (TField.natCast_succ_ne_zero (K := QStar) (b₀+n))
    (TField.natCast_succ_ne_zero (K := QStar) (b₀+TreeN.succ n)),hd,one_mul]

theorem p3n_inverse_M_decreases (i j : TreeN) (h : TreeN.PathLT i j) :
    TreeR.ofQ (inv (r249M j)) < TreeR.ofQ (inv (r249M i)) :=
  TreeR.ofQ_lt_ofQ (TOField.inv_lt_inv (TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ i))
    (TOField.natCast_lt (TreeN.PathLT.succ_lt _ _ h)))

theorem p3n_increment_decreases (i j : TreeN) (h : TreeN.PathLT i j) :
    TreeR.ofQ (p3fIncrementQ b (x::ρ) j) < TreeR.ofQ (p3fIncrementQ b (x::ρ) i) := by
  let C := TreeR.ofQ (p3bArityCoefficient b (Word.depth (x::ρ)))
  let N₀ := TreeR.ofQ (r249NormSq b (Word.depth (x::ρ)))
  let a := fun k : TreeN => TreeR.ofQ (inv (r249M k))
  have hC : 𝟘 < C := by
    rw [← TreeR.ofQ_zero]; exact TreeR.ofQ_lt_ofQ (p3b_arity_coefficient_pos b x ρ)
  have hN : 𝟘 < N₀ := by
    rw [← TreeR.ofQ_zero]; exact TreeR.ofQ_lt_ofQ (r249C_norm_pos b x ρ)
  have hp (k : TreeN) : 𝟘 < a k := by
    rw [← TreeR.ofQ_zero]; exact TreeR.ofQ_lt_ofQ (TOField.inv_pos (TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ k)))
  have h1 : a (b+j) < a (b+i) := p3n_inverse_M_decreases _ _ (TreeN.add_lt_add_left b h)
  have h2 : a (b+TreeN.succ j) < a (b+TreeN.succ i) := p3n_inverse_M_decreases _ _ (TreeN.add_lt_add_left b (TreeN.PathLT.succ_lt _ _ h))
  have hprod : a (b+j)*a (b+TreeN.succ j) < a (b+i)*a (b+TreeN.succ i) := by
    apply TreeR.lt_trans (TreeR.mul_lt_mul_of_pos_left (hp (b+j)) h2)
    rw [mul_comm (a (b+j)),mul_comm (a (b+i))]
    exact TreeR.mul_lt_mul_of_pos_left (hp (b+TreeN.succ i)) h1
  rw [p3n_increment_product_formula,p3n_increment_product_formula]
  simp only [TreeR.ofQ_mul]
  change (C*(a (b+j)*a (b+TreeN.succ j)))*N₀ < (C*(a (b+i)*a (b+TreeN.succ i)))*N₀
  rw [mul_comm (C*(a (b+j)*a (b+TreeN.succ j))) N₀,mul_comm (C*(a (b+i)*a (b+TreeN.succ i))) N₀]
  exact TreeR.mul_lt_mul_of_pos_left hN (TreeR.mul_lt_mul_of_pos_left hC hprod)

theorem p3n_directed_weight_decreases (i j k : TreeN) (hij : TreeN.PathLT i j) (hjk : TreeN.PathLT j k) :
    E (D k) (eval (p3nDirectedExpr o b x ρ i k) (D i)) <
      E (D j) (eval (p3nDirectedExpr o b x ρ i j) (D i)) := by
  rw [p3n_directed_forward_energy o b x ρ i k (TreeN.lt_trans hij hjk),p3n_directed_forward_energy o b x ρ i j hij,TreeR.ofQ_mul,TreeR.ofQ_mul]
  have hp : (𝟘 : TreeR QStar) < TreeR.ofQ (p3fIncrementQ b (x::ρ) i) := by
    rw [← TreeR.ofQ_zero]; exact TreeR.ofQ_lt_ofQ (p3f_incrementQ_pos b x ρ i)
  exact TreeR.mul_lt_mul_of_pos_left hp (p3n_increment_decreases b x ρ j k hjk)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3nRawCouplingExpr
#print axioms LocalStar.Rootless.p3n_raw_coupling
#print axioms LocalStar.Rootless.p3nDirectedExpr
#print axioms LocalStar.Rootless.p3n_directed_expr
#print axioms LocalStar.Rootless.p3n_directed_forward_energy
#print axioms LocalStar.Rootless.p3n_directed_forward_pos
#print axioms LocalStar.Rootless.p3n_directed_reverse_energy
#print axioms LocalStar.Rootless.p3n_increment_product_formula
#print axioms LocalStar.Rootless.p3n_inverse_M_decreases
#print axioms LocalStar.Rootless.p3n_increment_decreases
#print axioms LocalStar.Rootless.p3n_directed_weight_decreases
