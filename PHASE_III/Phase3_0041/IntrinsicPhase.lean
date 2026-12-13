import Phase3_0036.OrbitWeights
import Phase3_0030.RotationChord
import Phase3_0028.CircleParameter
import Phase3_0012.Compression
import Phase3_0009.ComplexModule
import Phase3_0009.PairDynamics
import Phase3_0010.MaskGeometry
import Phase3_0026.ConjugatedResponse

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3aq_rotation_inv_mul (z w : r173RotationCoord) :
    r173RotationInv (r173RotationMul z w) = r173RotationMul (r173RotationInv z) (r173RotationInv w) := by
  apply Prod.ext
  · change z.1*w.1 + -(z.2*w.2) = z.1*w.1 + -((-z.2)*(-w.2))
    rw [neg_mul_neg]
  · change -(z.2*w.1+z.1*w.2) = (-z.2)*w.1+z.1*(-w.2)
    rw [neg_add,neg_mul,mul_neg]

private theorem p3aq_rotation_inv_inv (z : r173RotationCoord) : r173RotationInv (r173RotationInv z) = z := by
  apply Prod.ext
  · rfl
  · exact neg_neg _

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "h" => p3hHermitian o b x ρ
local notation "C" => p3hPairComplexScale o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "O" => p3hPairZero o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "F" => (fun n => p3gPrefix (p3gTwice n))
local notation "P" => p3gFiniteProjection o b (x::ρ)
local notation "cut" => (fun n => p3iCutMask (p3gTwice n))

private theorem p3aq_phase_difference_realizes (A B : V) :
    R (A₊ A (A₋ B)) = omegaHaarCompletion_difference o (R A) (R B) := by
  unfold omegaHaarCompletion_difference
  rw [p3h_pair_realize_add,p3h_pair_realize_neg]

theorem p3aq_phase_inverse (z : r173RotationCoord) (hz : r173RotationUnit z) (A : V) :
    C z (C (r173RotationInv z) A) = A := by
  rw [p3i_complex_action_mul,r173Rotation_mul_inv z hz,p3i_complex_action_one]

theorem p3aq_phase_inverse_right (z : r173RotationCoord) (hz : r173RotationUnit z) (A : V) :
    C (r173RotationInv z) (C z A) = A := by
  rw [p3i_complex_action_mul,r173Rotation_mul_comm (r173RotationInv z) z,r173Rotation_mul_inv z hz,p3i_complex_action_one]

theorem p3aq_hermitian_phase_left (z : r173RotationCoord) (A B : V) :
    h (C z A) B = r173RotationMul (r173RotationInv z) (h A B) := by
  rw [p3h_hermitian_conjugate o b x ρ B (C z A),p3h_hermitian_complex_right,p3aq_rotation_inv_mul,
    p3h_hermitian_conjugate o b x ρ A B,p3aq_rotation_inv_inv]

theorem p3aq_phase_hermitian (z : r173RotationCoord) (hz : r173RotationUnit z) (A B : V) :
    h (C z A) (C z B) = h A B := by
  rw [p3h_hermitian_complex_right,p3aq_hermitian_phase_left,← r173Rotation_mul_assoc,
    r173Rotation_mul_inv z hz,r173Rotation_mul_comm r173RotationOne _,r173Rotation_mul_one]

theorem p3aq_phase_neg (z : r173RotationCoord) (A : V) : C z (A₋ A) = A₋ (C z A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (C z (A₋ A)) i = c (A₋ (C z A)) i
  unfold p3hPairComplexScale
  rw [p3z_skew_neg o b x ρ J (p3h_pair_J_skew o b x ρ) A]
  simp only [p3i_coeff_add,p3i_coeff_scale,p3i_coeff_neg]
  rw [neg_add,mul_neg,mul_neg]

theorem p3aq_phase_distance_scale (z : r173RotationCoord) (A B : V) :
    δ (R (C z A)) (R (C z B)) = r173RotationNorm z * δ (R A) (R B) := by
  unfold r73HaarSqDist
  rw [← p3aq_phase_difference_realizes o b x ρ (C z A) (C z B),← p3aq_phase_neg,
    ← p3i_complex_action_add_vector,← p3aq_phase_difference_realizes o b x ρ A B,
    ← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  exact p3i_complex_action_energy o b x ρ z (A₊ A (A₋ B))

theorem p3aq_phase_parameter_difference (z w : r173RotationCoord) (A : V) :
    A₊ (C z A) (A₋ (C w A)) = C (z.1+ -w.1,z.2+ -w.2) A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (A₊ (C z A) (A₋ (C w A))) i = c (C (z.1+ -w.1,z.2+ -w.2) A) i
  unfold p3hPairComplexScale
  simp only [p3i_coeff_add,p3i_coeff_scale,p3i_coeff_neg]
  change (z.1*c A i+z.2*c (J A) i)+ -(w.1*c A i+w.2*c (J A) i) =
    (z.1+ -w.1)*c A i+(z.2+ -w.2)*c (J A) i
  rw [right_distrib,right_distrib,neg_mul,neg_mul,neg_add]
  exact CSR.add_add_add_comm _ _ _ _

theorem p3aq_phase_chord_exact (z w : r173RotationCoord) (A : V) :
    δ (R (C z A)) (R (C w A)) = p3adChord z.1 z.2 w.1 w.2 * E A A := by
  unfold r73HaarSqDist
  rw [← p3aq_phase_difference_realizes o b x ρ (C z A) (C w A),p3aq_phase_parameter_difference,
    ← omegaHaarCompletion_pair_self]
  exact p3i_complex_action_energy o b x ρ (z.1+ -w.1,z.2+ -w.2) A

theorem p3aq_phase_parameter_bound (s t : TreeR QStar) (A : V) :
    δ (R (C (p3abCircleA s,p3abCircleD s) A)) (R (C (p3abCircleA t,p3abCircleD t) A)) ≤
      ((omegaRealTwo*omegaRealTwo)*((s+ -t)*(s+ -t)))*E A A := by
  rw [p3aq_phase_chord_exact]
  change p3abCircleChord s t * E A A ≤ _
  have he := TreeR.mul_le_mul_of_nonneg_left (p3h_pair_E_nonneg o b x ρ A) (p3ab_circle_chord_bound s t)
  rw [mul_comm (E A A) (p3abCircleChord s t),mul_comm (E A A) ((omegaRealTwo*omegaRealTwo)*((s+ -t)*(s+ -t)))] at he
  exact he

theorem p3aq_phase_mask_comm (s : TreeN → Bool)
    (hs : ∀ n, s (p3gTwice n) = s (TreeN.succ (p3gTwice n))) (z : r173RotationCoord) (A : V) :
    M s (C z A) = C z (M s A) := by
  unfold p3hPairComplexScale
  rw [p3i_mask_commutes_J o b x ρ s hs A]
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (M s (A₊ (Aₛ z.1 A) (Aₛ z.2 (J A)))) i =
    c (A₊ (Aₛ z.1 (M s A)) (Aₛ z.2 (M s (J A)))) i
  simp only [p3i_pair_mask_coeff,p3i_coeff_add,p3i_coeff_scale]
  cases s i
  · change (𝟘 : TreeR QStar) = z.1*𝟘+z.2*𝟘
    rw [mul_zero,mul_zero,zero_add]
  · rfl

theorem p3aq_phase_scale (z : r173RotationCoord) (r : TreeR QStar) (A : V) : C z (Aₛ r A) = Aₛ r (C z A) := by
  rw [← p3i_complex_action_real o b x ρ r A,p3i_complex_action_mul,
    r173Rotation_mul_comm z (r,𝟘),← p3i_complex_action_mul,p3i_complex_action_real]

theorem p3aq_phase_zero (z : r173RotationCoord) : C z O = O := by
  apply (p3h_pair_E_definite o b x ρ (C z O)).1
  rw [p3i_complex_action_energy,(p3h_pair_E_definite o b x ρ O).2 rfl,mul_zero]

theorem p3aq_phase_response_error (z : r173RotationCoord) (hz : r173RotationUnit z) (n : TreeN) (A : V) :
    δ (R (C z A)) (r181ResponseEval o (p3lCompressionExpr o b x ρ (C z) (F n) (F n)) (R A)) =
      δ (R A) (R (M (cut n) A)) := by
  rw [p3l_eval_prefix_compression o b x ρ (C z) (p3aq_phase_zero o b x ρ z)
    (p3i_complex_action_add_vector o b x ρ z) (p3aq_phase_scale o b x ρ z)]
  simp only [← p3i_pair_mask_realizes_projection o b x ρ (p3gTwice n)]
  rw [p3aq_phase_mask_comm o b x ρ (cut n) (p3i_even_cut_mask n) z,
    p3j_mask_idempotent,p3aq_phase_distance_scale]
  change r173RotationNorm z * δ (R A) (R (M (cut n) A)) = _
  rw [hz,one_mul]

theorem p3aq_phase_limit_response_error (z : r173RotationCoord) (hz : r173RotationUnit z) (n : TreeN) (A : V)
    (hA : R A = p3cArityLimit o b (x::ρ)) :
    δ (R (C z A)) (r181ResponseEval o (p3lCompressionExpr o b x ρ (C z) (F n) (F n)) (R A)) =
      ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+p3gTwice n)) := by
  rw [p3aq_phase_response_error o b x ρ z hz,p3ak_limit_probe_tail_exact o b x ρ A hA n]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3aq_phase_inverse
#print axioms LocalStar.Rootless.p3aq_phase_inverse_right
#print axioms LocalStar.Rootless.p3aq_hermitian_phase_left
#print axioms LocalStar.Rootless.p3aq_phase_hermitian
#print axioms LocalStar.Rootless.p3aq_phase_neg
#print axioms LocalStar.Rootless.p3aq_phase_distance_scale
#print axioms LocalStar.Rootless.p3aq_phase_parameter_difference
#print axioms LocalStar.Rootless.p3aq_phase_chord_exact
#print axioms LocalStar.Rootless.p3aq_phase_parameter_bound
#print axioms LocalStar.Rootless.p3aq_phase_mask_comm
#print axioms LocalStar.Rootless.p3aq_phase_scale
#print axioms LocalStar.Rootless.p3aq_phase_zero
#print axioms LocalStar.Rootless.p3aq_phase_response_error
#print axioms LocalStar.Rootless.p3aq_phase_limit_response_error
