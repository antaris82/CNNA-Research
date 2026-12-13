import Phase3_0011.ResponseCoupling
import Phase3_0010.DiagonalObstruction
import Phase3_0009.PairDynamics
import Phase3_0006.ChainHilbert
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Phase3_0009.PairMasks
import Phase3_0009.ProjectionLimits
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Rootless_Global.G0j40PinnedRealEnergyAlgebra
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)

def p3kPairMatrixUnit (j i : TreeN) (A : H) : H := Aₛ (c A i) (u j)

theorem p3k_pair_matrix_unit_response (j i : TreeN) (A : H) :
    R (p3kPairMatrixUnit o b x ρ j i A) = p3kNormalizedMatrixUnit o b x ρ j i (R A) := by
  unfold p3kPairMatrixUnit
  rw [p3h_pair_realize_scale,p3i_pair_unit_realize,p3k_normalized_matrix_unit_realized] <;> rfl

theorem p3k_unit_coefficient_self (i : TreeN) : c (u i) i = 𝟙 := by
  unfold p3iPairCoefficient
  rw [p3i_pair_unit_realize,p3f_unit_increment_self]

theorem p3k_matrix_unit_coefficient (j i l : TreeN) (A : H) :
    c (p3kPairMatrixUnit o b x ρ j i A) l = c A i * c (u j) l := by
  unfold p3kPairMatrixUnit
  rw [p3i_coeff_scale]

theorem p3k_matrix_unit_on_unit (j i : TreeN) : p3kPairMatrixUnit o b x ρ j i (u i) = u j := by
  unfold p3kPairMatrixUnit
  rw [p3k_unit_coefficient_self,p3h_pair_scale_one]

theorem p3k_matrix_unit_comp (k j i : TreeN) (A : H) :
    p3kPairMatrixUnit o b x ρ k j (p3kPairMatrixUnit o b x ρ j i A) = p3kPairMatrixUnit o b x ρ k i A := by
  unfold p3kPairMatrixUnit
  rw [p3i_coeff_scale,p3k_unit_coefficient_self,mul_one]

theorem p3k_matrix_unit_comp_disjoint (k l j i : TreeN) (h : l ≠ j) (A : H) :
    p3kPairMatrixUnit o b x ρ k l (p3kPairMatrixUnit o b x ρ j i A) = Aₛ 𝟘 (u k) := by
  unfold p3kPairMatrixUnit
  rw [p3i_coeff_scale,p3j_unit_offdiag o b x ρ l j h,mul_zero]

theorem p3k_matrix_unit_adjoint (j i : TreeN) (A B : H) :
    E (p3kPairMatrixUnit o b x ρ j i A) B = E A (p3kPairMatrixUnit o b x ρ i j B) := by
  unfold p3hPairE p3kPairMatrixUnit
  rw [p3h_pair_realize_scale,p3h_pair_realize_scale,p3i_pair_unit_realize,p3i_pair_unit_realize,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm o (R A) (e i)]
  change c A i * c B j = c B j * c A i
  exact mul_comm _ _

def p3kPairSkew (j i : TreeN) (A : H) : H := A₊ (p3kPairMatrixUnit o b x ρ j i A) (A₋ (p3kPairMatrixUnit o b x ρ i j A))

theorem p3k_pair_skew_adjoint (j i : TreeN) (A B : H) : E (p3kPairSkew o b x ρ j i A) B = -E A (p3kPairSkew o b x ρ j i B) := by
  unfold p3kPairSkew
  change omegaHaarCompletion_pair o (R (A₊ (p3kPairMatrixUnit o b x ρ j i A) (A₋ (p3kPairMatrixUnit o b x ρ i j A)))) (R B) = _
  rw [p3h_pair_realize_add,p3h_pair_realize_neg,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_neg_left]
  change E (p3kPairMatrixUnit o b x ρ j i A) B + -E (p3kPairMatrixUnit o b x ρ i j A) B = -E A (A₊ (p3kPairMatrixUnit o b x ρ j i B) (A₋ (p3kPairMatrixUnit o b x ρ i j B)))
  rw [p3k_matrix_unit_adjoint,p3k_matrix_unit_adjoint]
  change E A (p3kPairMatrixUnit o b x ρ i j B) + -E A (p3kPairMatrixUnit o b x ρ j i B) = -omegaHaarCompletion_pair o (R A) (R (A₊ (p3kPairMatrixUnit o b x ρ j i B) (A₋ (p3kPairMatrixUnit o b x ρ i j B))))
  rw [p3h_pair_realize_add,p3h_pair_realize_neg,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right]
  exact (CRing.neg_sub' _ _).symm

theorem p3k_unit_difference_energy (a : TreeR QStar) :
    E (A₊ (u (TreeN.succ TreeN.zero)) (A₋ (Aₛ a (u TreeN.zero))))
      (A₊ (u (TreeN.succ TreeN.zero)) (A₋ (Aₛ a (u TreeN.zero)))) = 𝟙 + a*a := by
  unfold p3hPairE
  have h0 := p3f_unit_increment_self o b x ρ TreeN.zero
  have h1 := p3f_unit_increment_self o b x ρ (TreeN.succ TreeN.zero)
  have h10 := p3f_unit_increment_pair_distinct o b (x::ρ) (TreeN.succ TreeN.zero) TreeN.zero (by decide)
  have h01 := p3f_unit_increment_pair_distinct o b (x::ρ) TreeN.zero (TreeN.succ TreeN.zero) (by decide)
  simp only [p3h_pair_realize_add,p3h_pair_realize_neg,p3h_pair_realize_scale,p3i_pair_unit_realize,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_left,
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    h0,h1,h01,h10,mul_zero,neg_zero,zero_add,add_zero,mul_one,mul_neg,neg_neg]

theorem p3k_diag_error (S : H → H) (hS : p3jDiagonal o b x ρ S) :
    let a := c (S (u TreeN.zero)) TreeN.zero
    E (A₊ (J (u TreeN.zero)) (A₋ (S (u TreeN.zero)))) (A₊ (J (u TreeN.zero)) (A₋ (S (u TreeN.zero)))) = 𝟙 + a*a := by
  let a := c (S (u TreeN.zero)) TreeN.zero
  have h : S (u TreeN.zero) = Aₛ a (u TreeN.zero) := p3j_diag_unit_eigen o b x ρ S hS TreeN.zero
  have hJ : J (u TreeN.zero) = u (TreeN.succ TreeN.zero) := p3i_pair_unit_J_odd o b x ρ TreeN.zero
  change E (A₊ (J (u TreeN.zero)) (A₋ (S (u TreeN.zero)))) (A₊ (J (u TreeN.zero)) (A₋ (S (u TreeN.zero)))) = 𝟙 + a*a
  calc
    _ = E (A₊ (u (TreeN.succ TreeN.zero)) (A₋ (Aₛ a (u TreeN.zero)))) (A₊ (u (TreeN.succ TreeN.zero)) (A₋ (Aₛ a (u TreeN.zero)))) :=
      congrArg (fun B => E B B) (calc
        _ = A₊ (u (TreeN.succ TreeN.zero)) (A₋ (S (u TreeN.zero))) := congrArg (fun B => A₊ B (A₋ (S (u TreeN.zero)))) hJ
        _ = _ := congrArg (fun B => A₊ (u (TreeN.succ TreeN.zero)) (A₋ B)) h)
    _ = _ := p3k_unit_difference_energy o b x ρ a

theorem p3k_diag_error_lower (S : H → H) (hS : p3jDiagonal o b x ρ S) :
    (𝟙 : TreeR QStar) ≤ E (A₊ (J (u TreeN.zero)) (A₋ (S (u TreeN.zero)))) (A₊ (J (u TreeN.zero)) (A₋ (S (u TreeN.zero)))) := by
  rw [p3k_diag_error o b x ρ S hS]
  have h := TreeR.add_le_add_left (𝟙 : TreeR QStar) (omegaReal_square_nonneg (c (S (u TreeN.zero)) TreeN.zero))
  rw [add_zero] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3kPairMatrixUnit
#print axioms LocalStar.Rootless.p3k_pair_matrix_unit_response
#print axioms LocalStar.Rootless.p3k_unit_coefficient_self
#print axioms LocalStar.Rootless.p3k_matrix_unit_coefficient
#print axioms LocalStar.Rootless.p3k_matrix_unit_on_unit
#print axioms LocalStar.Rootless.p3k_matrix_unit_comp
#print axioms LocalStar.Rootless.p3k_matrix_unit_comp_disjoint
#print axioms LocalStar.Rootless.p3k_matrix_unit_adjoint
#print axioms LocalStar.Rootless.p3kPairSkew
#print axioms LocalStar.Rootless.p3k_pair_skew_adjoint
#print axioms LocalStar.Rootless.p3k_unit_difference_energy
#print axioms LocalStar.Rootless.p3k_diag_error
#print axioms LocalStar.Rootless.p3k_diag_error_lower
