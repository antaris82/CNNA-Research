import Phase3_0016.TransferLoss
import Phase3_0015.PairQuadraticScore
import Phase3_0012.Compression
import Phase3_0011.GlobalMatrixUnits
import Phase3_0006.NamedSeries
import Phase3_0010.DiagonalObstruction
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "eval" => r181ResponseEval o
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "S" => SComplex.sumRL

def p3pEnergyDiagonalExpr : List TreeN → R181ResponseExpr
  | [] => .scale 𝟘 .unit
  | i::I => .sum (.scale (d i) (p3kGlobalMatrixExpr o b x ρ i i)) (p3pEnergyDiagonalExpr I)

def p3pEnergyDiagonal (I : List TreeN) (A : V) : V := p3lPairSum o b x ρ (fun i => d i*c A i) I

theorem p3p_eval_energy_diagonal (I : List TreeN) (A : V) :
    eval (p3pEnergyDiagonalExpr o b x ρ I) (R A) = R (p3pEnergyDiagonal o b x ρ I A) := by
  induction I with
  | nil =>
    change omegaHaarCompletion_scale o 𝟘 (R A) = R (p3hPairZero o b x ρ)
    rw [omegaHaarCompletion_scale_zero,p3h_pair_realize_zero]
  | cons i I ih =>
    change omegaHaarCompletion_add o (omegaHaarCompletion_scale o (d i) (eval (p3kGlobalMatrixExpr o b x ρ i i) (R A)))
      (eval (p3pEnergyDiagonalExpr o b x ρ I) (R A)) = R (A₊ (Aₛ (d i*c A i) (u i)) (p3pEnergyDiagonal o b x ρ I A))
    rw [p3k_global_matrix_realized,ih,p3h_pair_realize_add,p3h_pair_realize_scale]
    unfold p3kPairMatrixUnit
    rw [p3h_pair_realize_scale,omegaHaarCompletion_scale_mul]

theorem p3p_energy_diagonal_coeff (I : List TreeN) (hI : NodupL I) (A : V) (j : TreeN) (hj : InL j I) :
    c (p3pEnergyDiagonal o b x ρ I A) j = d j*c A j := by
  unfold p3iPairCoefficient p3pEnergyDiagonal
  rw [p3l_pair_sum_realize]
  exact p3f_unit_coefficient o b x ρ I hI _ j hj

theorem p3p_energy_diagonal_unit (I : List TreeN) (hI : NodupL I) (i : TreeN) (hi : InL i I) :
    p3pEnergyDiagonal o b x ρ I (u i) = Aₛ (d i) (u i) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro j
  change c (p3pEnergyDiagonal o b x ρ I (u i)) j = c (Aₛ (d i) (u i)) j
  rw [p3i_coeff_scale]
  by_cases hj : j = i
  · subst j
    rw [p3p_energy_diagonal_coeff o b x ρ I hI _ i hi]
  · rw [p3j_unit_offdiag o b x ρ j i hj,mul_zero]
    unfold p3iPairCoefficient p3pEnergyDiagonal
    rw [p3l_pair_sum_realize,p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_eq_zero
    intro k hk
    by_cases hki : k = i
    · subst k
      rw [p3f_unit_increment_pair_distinct o b (x::ρ) j i hj,mul_zero]
    · rw [p3j_unit_offdiag o b x ρ k i hki,mul_zero,zero_mul]

def p3pEnergyCommutator (I : List TreeN) (T : V → V) (A : V) : V :=
  A₊ (p3pEnergyDiagonal o b x ρ I (T A)) (A₋ (T (p3pEnergyDiagonal o b x ρ I A)))

theorem p3p_energy_commutator_entry (I : List TreeN) (hI : NodupL I) (T : V → V)
    (hs : ∀ A B, E (T A) B = -E A (T B)) (i j : TreeN) (hi : InL i I) (hj : InL j I) :
    c (p3pEnergyCommutator o b x ρ I T (u i)) j = (d j + -d i)*c (T (u i)) j := by
  unfold p3pEnergyCommutator
  rw [p3i_coeff_add,p3i_coeff_neg,p3p_energy_diagonal_coeff o b x ρ I hI _ j hj,
    p3p_energy_diagonal_unit o b x ρ I hI i hi,p3o_pair_skew_scalar o b x ρ T hs,p3i_coeff_scale,
    right_distrib,neg_mul]

theorem p3p_energy_commutator_square (I : List TreeN) (hI : NodupL I) (T : V → V)
    (hs : ∀ A B, E (T A) B = -E A (T B)) :
    p3pDoubleSum I I (p3pTransfer o b x ρ (p3pEnergyCommutator o b x ρ I T)) =
      p3pCommutatorEnergy I d (p3pTransfer o b x ρ T) := by
  unfold p3pDoubleSum p3pCommutatorEnergy p3pTransfer
  apply SComplex.sumRL_congr
  intro i hi
  apply SComplex.sumRL_congr
  intro j hj
  rw [p3p_energy_commutator_entry o b x ρ I hI T hs i j hi hj,mul_mul_mul_comm]
  rw [← LocalStar.neg_sub_eq (d i) (d j),neg_mul_neg]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pEnergyDiagonalExpr
#print axioms LocalStar.Rootless.p3pEnergyDiagonal
#print axioms LocalStar.Rootless.p3p_eval_energy_diagonal
#print axioms LocalStar.Rootless.p3p_energy_diagonal_coeff
#print axioms LocalStar.Rootless.p3p_energy_diagonal_unit
#print axioms LocalStar.Rootless.p3pEnergyCommutator
#print axioms LocalStar.Rootless.p3p_energy_commutator_entry
#print axioms LocalStar.Rootless.p3p_energy_commutator_square
