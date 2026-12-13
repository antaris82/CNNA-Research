import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Phase3_0008.PairSpaceLaws
import Phase3_0008.PairSpace
import Rootless_Global.G637HaarRotationCoordinates
import Rootless_Global.G558HaarCompletionCommutator
import Rootless_Global.G559HaarCommutatorSkew
import Rootless_Global.G557HaarCompletionModuleLaws

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "Z" => p3hPairZero o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "K" => p3hPairK o b x ρ
local notation "h" => p3hHermitian o b x ρ
local notation "C" => p3hPairComplexScale o b x ρ

theorem p3i_pair_E_ext (A B : H) (he : ∀ X : H, E X A = E X B) : A = B := by
  let D := A₊ A (A₋ B)
  have hd : R D = omegaHaarCompletion_difference o (R A) (R B) := by
    unfold D omegaHaarCompletion_difference
    rw [p3h_pair_realize_add,p3h_pair_realize_neg]
  have hz : E D D = 𝟘 := by
    change omegaHaarCompletion_pair o (R D) (R D) = 𝟘
    rw [hd,omegaHaarCompletion_pair_difference_right]
    have hp := he D
    unfold p3hPairE at hp
    rw [hd] at hp
    rw [hp,add_neg_cancel]
  have hD := (p3h_pair_E_definite o b x ρ D).1 hz
  have h0 : omegaHaarCompletion_difference o (R A) (R B) = omegaHaarCompletion_zero o := by
    rw [← hd,hD,p3h_pair_realize_zero]
  apply p3h_pair_realize_injective o b x ρ
  exact (omegaHaarCompletion_difference_zero_iff o _ _).1 h0

theorem p3i_hermitian_ext (A B : H) (he : ∀ X : H, h X A = h X B) : A = B :=
  p3i_pair_E_ext o b x ρ A B (fun X => congrArg Prod.fst (he X))

def p3iComplexAdd (z w : r173RotationCoord) : r173RotationCoord := (z.1+w.1,z.2+w.2)

theorem p3i_hermitian_add_right (X A B : H) : h X (A₊ A B) = p3iComplexAdd (h X A) (h X B) := by
  apply Prod.ext
  · exact p3h_pair_E_add_right o b x ρ X A B
  · exact p3h_pair_E_add_right o b x ρ (J X) A B

theorem p3i_complex_mul_add_left (z w v : r173RotationCoord) :
    r173RotationMul (p3iComplexAdd z w) v = p3iComplexAdd (r173RotationMul z v) (r173RotationMul w v) := by
  apply Prod.ext
  · change (z.1+w.1)*v.1 + -((z.2+w.2)*v.2) = (z.1*v.1 + -(z.2*v.2))+(w.1*v.1 + -(w.2*v.2))
    rw [right_distrib,right_distrib,neg_add]
    exact CSR.add_add_add_comm _ _ _ _
  · change (z.2+w.2)*v.1+(z.1+w.1)*v.2 = (z.2*v.1+z.1*v.2)+(w.2*v.1+w.1*v.2)
    rw [right_distrib,right_distrib]
    exact CSR.add_add_add_comm _ _ _ _

theorem p3i_complex_mul_add_right (z w v : r173RotationCoord) :
    r173RotationMul z (p3iComplexAdd w v) = p3iComplexAdd (r173RotationMul z w) (r173RotationMul z v) := by
  rw [r173Rotation_mul_comm z _,p3i_complex_mul_add_left,r173Rotation_mul_comm w z,r173Rotation_mul_comm v z]

theorem p3i_complex_action_one (A : H) : C r173RotationOne A = A := by
  apply p3i_hermitian_ext o b x ρ
  intro X
  rw [p3h_hermitian_complex_right,r173Rotation_mul_comm r173RotationOne _,r173Rotation_mul_one]

theorem p3i_complex_action_mul (z w : r173RotationCoord) (A : H) : C z (C w A) = C (r173RotationMul z w) A := by
  apply p3i_hermitian_ext o b x ρ
  intro X
  rw [p3h_hermitian_complex_right,p3h_hermitian_complex_right,p3h_hermitian_complex_right,r173Rotation_mul_assoc]

theorem p3i_complex_action_add_scalar (z w : r173RotationCoord) (A : H) : C (p3iComplexAdd z w) A = A₊ (C z A) (C w A) := by
  apply p3i_hermitian_ext o b x ρ
  intro X
  rw [p3h_hermitian_complex_right,p3i_hermitian_add_right,p3h_hermitian_complex_right,p3h_hermitian_complex_right,p3i_complex_mul_add_left]

theorem p3i_complex_action_add_vector (z : r173RotationCoord) (A B : H) : C z (A₊ A B) = A₊ (C z A) (C z B) := by
  apply p3i_hermitian_ext o b x ρ
  intro X
  rw [p3h_hermitian_complex_right,p3i_hermitian_add_right,p3i_hermitian_add_right,p3h_hermitian_complex_right,p3h_hermitian_complex_right,p3i_complex_mul_add_right]

theorem p3i_complex_action_real (r : TreeR QStar) (A : H) : C (r,𝟘) A = Aₛ r A := by
  apply p3h_pair_realize_injective o b x ρ
  unfold p3hPairComplexScale
  rw [p3h_pair_realize_add,p3h_pair_realize_scale o b x ρ 𝟘,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem p3i_complex_action_i (A : H) : C (𝟘,𝟙) A = J A := by
  apply p3h_pair_realize_injective o b x ρ
  unfold p3hPairComplexScale
  rw [p3h_pair_realize_add,p3h_pair_realize_scale,p3h_pair_realize_scale,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add]

theorem p3i_complex_action_zero (A : H) : C (𝟘,𝟘) A = Z := by
  rw [p3i_complex_action_real]
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_scale,omegaHaarCompletion_scale_zero,p3h_pair_realize_zero]

theorem p3i_complex_action_K (z : r173RotationCoord) (A : H) : K (C z A) = C (r173RotationInv z) (K A) := by
  unfold p3hPairComplexScale r173RotationInv
  rw [p3h_pair_K_add,p3h_pair_K_scale,p3h_pair_K_scale]
  apply congrArg (A₊ (Aₛ z.1 (K A)))
  have hj := p3h_pair_JK_anticommute o b x ρ A
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_scale,p3h_pair_realize_scale,hj,p3h_pair_realize_neg]
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,mul_neg,neg_mul,neg_neg]

theorem p3i_complex_action_energy (z : r173RotationCoord) (A : H) : E (C z A) (C z A) = r173RotationNorm z * E A A := by
  have hc : h (C z A) (C z A) = r173RotationMul z (r173RotationMul (r173RotationInv z) (h A A)) := by
    rw [p3h_hermitian_complex_right]
    apply congrArg (r173RotationMul z)
    rw [p3h_hermitian_conjugate o b x ρ A (C z A),p3h_hermitian_complex_right,p3h_hermitian_diagonal]
    apply Prod.ext
    · change z.1 * E A A + -(z.2 * 𝟘) = z.1 * E A A + -((-z.2)*𝟘)
      simp only [mul_zero]
    · change -(z.2 * E A A + z.1 * 𝟘) = (-z.2) * E A A + z.1 * 𝟘
      simp only [mul_zero,add_zero,neg_mul]
  have he := congrArg Prod.fst hc
  rw [← r173Rotation_mul_assoc,p3h_hermitian_diagonal o b x ρ A] at he
  change E (C z A) (C z A) = (z.1*z.1 + -(z.2*(-z.2))) * E A A + -((z.2*z.1+z.1*(-z.2))*𝟘) at he
  rw [mul_neg,neg_neg,mul_zero,neg_zero,add_zero] at he
  exact he

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3i_pair_E_ext
#print axioms LocalStar.Rootless.p3i_hermitian_ext
#print axioms LocalStar.Rootless.p3iComplexAdd
#print axioms LocalStar.Rootless.p3i_hermitian_add_right
#print axioms LocalStar.Rootless.p3i_complex_mul_add_left
#print axioms LocalStar.Rootless.p3i_complex_mul_add_right
#print axioms LocalStar.Rootless.p3i_complex_action_one
#print axioms LocalStar.Rootless.p3i_complex_action_mul
#print axioms LocalStar.Rootless.p3i_complex_action_add_scalar
#print axioms LocalStar.Rootless.p3i_complex_action_add_vector
#print axioms LocalStar.Rootless.p3i_complex_action_real
#print axioms LocalStar.Rootless.p3i_complex_action_i
#print axioms LocalStar.Rootless.p3i_complex_action_zero
#print axioms LocalStar.Rootless.p3i_complex_action_K
#print axioms LocalStar.Rootless.p3i_complex_action_energy
