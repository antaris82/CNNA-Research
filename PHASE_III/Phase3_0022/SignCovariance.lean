import Phase3_0022.SignActions
import Phase3_0010.LimitInSpan
import Phase3_0011.MatrixUnits

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "D" => p3vDiagonal o b x ρ
local notation "L" => p3cArityLimit o b (x::ρ)

theorem p3v_diagonal_mask_commute (s m : TreeN → Bool) (A : V) : D s (M m A) = M m (D s A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (M m A)) i = c (M m (D s A)) i
  rw [p3v_diagonal_coeff,p3i_pair_mask_coeff,p3i_pair_mask_coeff,p3v_diagonal_coeff]
  cases m i with
  | false => change p3iSign (s i)*𝟘 = 𝟘; exact mul_zero _
  | true => rfl

theorem p3v_diagonal_unit (s : TreeN → Bool) (i : TreeN) : D s (u i) = Aₛ (p3iSign (s i)) (u i) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro j
  change c (D s (u i)) j = c (Aₛ (p3iSign (s i)) (u i)) j
  rw [p3v_diagonal_coeff,p3i_coeff_scale]
  by_cases h : j = i
  · subst j; rfl
  · rw [p3j_unit_offdiag o b x ρ j i h]; simp only [mul_zero]

theorem p3v_diagonal_matrix_conjugation (s : TreeN → Bool) (j i : TreeN) (A : V) :
    D s (p3kPairMatrixUnit o b x ρ j i (D s A)) = Aₛ (p3iSign (s j)*p3iSign (s i)) (p3kPairMatrixUnit o b x ρ j i A) := by
  unfold p3kPairMatrixUnit
  rw [p3v_diagonal_scale,p3v_diagonal_unit,p3v_diagonal_coeff,p3h_pair_scale_mul,p3h_pair_scale_mul]
  apply congrArg (fun r : TreeR QStar => Aₛ r (u j))
  rw [mul_comm (p3iSign (s i)*c A i) (p3iSign (s j)),← mul_assoc]

theorem p3v_limit_coeff_nonzero (A : V) (hA : R A = L) (i : TreeN) : c A i ≠ 𝟘 := by
  intro hz
  have h := p3j_limit_scaled_increment o b x ρ i
  rw [← hA] at h
  change omegaHaarCompletion_scale o (c A i) (p3fUnitIncrement o b (x::ρ) i) = p3bPathIncrement o b (x::ρ) i at h
  rw [hz,omegaHaarCompletion_scale_zero] at h
  have he := p3f_increment_pair_rational o b (x::ρ) i
  rw [← h,omegaHaarCompletion_pair_zero_left] at he
  have hq : (𝟘 : QStar) = p3fIncrementQ b (x::ρ) i := TreeR.ofQ_injective (by rw [TreeR.ofQ_zero]; exact he)
  exact LocalStar.ne_zero_of_pos (p3f_incrementQ_pos b x ρ i) hq.symm

theorem p3v_fixed_nonzero_sign (s : TreeN → Bool) (A : V) (i : TreeN) (ha : c A i ≠ 𝟘) (h : D s A = A) : s i = true := by
  cases hs : s i with
  | true => rfl
  | false =>
    have he := congrArg (fun B : V => c B i) h
    change c (D s A) i = c A i at he
    rw [p3v_diagonal_coeff,hs] at he
    change (-𝟙 : TreeR QStar)*c A i = c A i at he
    rw [neg_mul,one_mul] at he
    have hz : omegaRealTwo*c A i = 𝟘 := by
      calc
        _ = c A i+c A i := omegaRealTwo_mul_eq_add _
        _ = -c A i+c A i := congrArg (fun z : TreeR QStar => z+c A i) he.symm
        _ = _ := neg_add_cancel _
    have hf := congrArg (fun z : TreeR QStar => TreeR.ofQ (eps (K := QStar) TreeN.one)*z) hz
    try dsimp only at hf
    rw [← mul_assoc,r165Half_two,one_mul,mul_zero] at hf
    exact False.elim (ha hf)

theorem p3v_limit_fixed_sign (s : TreeN → Bool) (A : V) (hA : R A = L) (h : D s A = A) (i : TreeN) : s i = true :=
  p3v_fixed_nonzero_sign o b x ρ s A i (p3v_limit_coeff_nonzero o b x ρ A hA i) h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3v_diagonal_mask_commute
#print axioms LocalStar.Rootless.p3v_diagonal_unit
#print axioms LocalStar.Rootless.p3v_diagonal_matrix_conjugation
#print axioms LocalStar.Rootless.p3v_limit_coeff_nonzero
#print axioms LocalStar.Rootless.p3v_fixed_nonzero_sign
#print axioms LocalStar.Rootless.p3v_limit_fixed_sign
