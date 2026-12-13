import Phase3_0009.PairMasks
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpace
import Rootless_Global.G548HaarCompletionDiagonal
import Rootless_Global.G550HaarCompletionBilinearEnergy
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Rootless_F0_A0.PrimitiveOmegaCore
import Phase3_0009.ProjectionLimits
import Phase3_0009.PairDynamics
import Phase3_0006.ChainHilbert
import Phase3_0008.PairSpaceLaws
import Rootless_Global.G554HaarCompletionScalarPairing

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)

def p3jDiagonal (S : H → H) : Prop := ∀ i j, i ≠ j → c (S (u j)) i = 𝟘

theorem p3j_unit_offdiag (i j : TreeN) (h : i ≠ j) : c (u j) i = 𝟘 := by
  unfold p3iPairCoefficient
  rw [p3i_pair_unit_realize,p3f_unit_increment_pair_distinct o b (x::ρ) i j h]

theorem p3j_diag_identity : p3jDiagonal o b x ρ (fun A => A) := p3j_unit_offdiag o b x ρ

theorem p3j_diag_reflection (n : TreeN) : p3jDiagonal o b x ρ (p3iPairReflection o b x ρ n) := by
  intro i j h
  rw [p3i_pair_reflection_coeff,p3j_unit_offdiag o b x ρ i j h,mul_zero]

theorem p3j_diag_response (n m : TreeN) : p3jDiagonal o b x ρ (p3iPairResponse o b x ρ n m) := by
  intro i j h
  rw [p3i_pair_response_coeff,p3j_unit_offdiag o b x ρ i j h,mul_zero]

theorem p3j_diag_add (S T : H → H) (hS : p3jDiagonal o b x ρ S) (hT : p3jDiagonal o b x ρ T) :
    p3jDiagonal o b x ρ (fun A => A₊ (S A) (T A)) := by
  intro i j h
  change c (A₊ (S (u j)) (T (u j))) i = 𝟘
  rw [p3i_coeff_add,hS i j h,hT i j h,add_zero]

theorem p3j_diag_scale (r : TreeR QStar) (S : H → H) (hS : p3jDiagonal o b x ρ S) :
    p3jDiagonal o b x ρ (fun A => Aₛ r (S A)) := by
  intro i j h
  change c (Aₛ r (S (u j))) i = 𝟘
  rw [p3i_coeff_scale,hS i j h,mul_zero]

theorem p3j_diag_unit_eigen (S : H → H) (hS : p3jDiagonal o b x ρ S) (j : TreeN) : S (u j) = Aₛ (c (S (u j)) j) (u j) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (S (u j)) i = c (Aₛ (c (S (u j)) j) (u j)) i
  rw [p3i_coeff_scale]
  by_cases h : i = j
  · subst i
    have he : c (u j) j = 𝟙 := by
      unfold p3iPairCoefficient
      rw [p3i_pair_unit_realize,p3f_unit_increment_self]
    rw [he,mul_one]
  · rw [hS i j h,p3j_unit_offdiag o b x ρ i j h,mul_zero]

theorem p3j_diag_comp (S T : H → H) (hS : p3jDiagonal o b x ρ S) (hT : p3jDiagonal o b x ρ T)
    (hs : ∀ r A, S (Aₛ r A) = Aₛ r (S A)) : p3jDiagonal o b x ρ (fun A => S (T A)) := by
  intro i j h
  change c (S (T (u j))) i = 𝟘
  rw [p3j_diag_unit_eigen o b x ρ T hT j,hs,p3i_coeff_scale,hS i j h,mul_zero]

theorem p3j_diag_strong_limit (S : TreeN → H → H) (T : H → H)
    (hd : ∀ n, p3jDiagonal o b x ρ (S n))
    (hl : ∀ j, OmegaHaarCompletionConverges o (fun n => R (S n (u j))) (R (T (u j)))) : p3jDiagonal o b x ρ T := by
  intro i j h
  exact p3f_pair_zero_of_strong_limit o _ _ (e i) (hl j) (fun n => hd n i j h)

theorem p3j_J_offdiag (k : TreeN) : c (J (u (p3gTwice k))) (TreeN.succ (p3gTwice k)) = 𝟙 := by
  rw [p3i_pair_unit_J_odd]
  unfold p3iPairCoefficient
  rw [p3i_pair_unit_realize,p3f_unit_increment_self]

theorem p3j_J_not_diagonal : ¬ p3jDiagonal o b x ρ J := by
  intro h
  have hn : TreeN.succ (p3gTwice TreeN.zero) ≠ p3gTwice TreeN.zero := by decide
  have he := h _ _ hn
  rw [p3j_J_offdiag] at he
  have hq : TreeR.ofQ (𝟙 : QStar) = TreeR.ofQ 𝟘 := by rw [TreeR.ofQ_one,TreeR.ofQ_zero]; exact he
  exact (Ne.symm (TOField.ne_of_lt (show (𝟘 : QStar) < 𝟙 by decide +kernel))) (TreeR.ofQ_injective hq)

theorem p3j_J_no_diagonal_strong_limit (S : TreeN → H → H) (hd : ∀ n, p3jDiagonal o b x ρ (S n)) :
    ¬ OmegaHaarCompletionConverges o (fun n => R (S n (u TreeN.zero))) (R (J (u TreeN.zero))) := by
  intro h
  have he := p3f_pair_zero_of_strong_limit o _ _ (e (TreeN.succ TreeN.zero)) h
    (fun n => hd n (TreeN.succ TreeN.zero) TreeN.zero (by decide))
  change c (J (u (p3gTwice TreeN.zero))) (TreeN.succ (p3gTwice TreeN.zero)) = 𝟘 at he
  rw [p3j_J_offdiag] at he
  have hq : TreeR.ofQ (𝟙 : QStar) = TreeR.ofQ 𝟘 := by rw [TreeR.ofQ_one,TreeR.ofQ_zero]; exact he
  exact (Ne.symm (TOField.ne_of_lt (show (𝟘 : QStar) < 𝟙 by decide +kernel))) (TreeR.ofQ_injective hq)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3jDiagonal
#print axioms LocalStar.Rootless.p3j_unit_offdiag
#print axioms LocalStar.Rootless.p3j_diag_identity
#print axioms LocalStar.Rootless.p3j_diag_reflection
#print axioms LocalStar.Rootless.p3j_diag_response
#print axioms LocalStar.Rootless.p3j_diag_add
#print axioms LocalStar.Rootless.p3j_diag_scale
#print axioms LocalStar.Rootless.p3j_diag_unit_eigen
#print axioms LocalStar.Rootless.p3j_diag_comp
#print axioms LocalStar.Rootless.p3j_diag_strong_limit
#print axioms LocalStar.Rootless.p3j_J_offdiag
#print axioms LocalStar.Rootless.p3j_J_not_diagonal
#print axioms LocalStar.Rootless.p3j_J_no_diagonal_strong_limit
