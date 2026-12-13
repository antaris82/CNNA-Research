import Rootless_Global.G637HaarRotationCoordinates
import Phase3_0009.ProjectionLimits
import Phase3_0006.ChainHilbert
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpace
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G0j47StrongEnergyLimitUniqueness
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Phase3_0009.PairMasks
import Phase3_0009.ComplexModule
import Phase3_0008.PairSpaceLaws
import Rootless_Global.G563HaarSectorReflection
import Rootless_Global.G564HaarReversibleResponseStep
import Rootless_Global.G559HaarCommutatorSkew
import Rootless_Global.G0j40PinnedRealEnergyAlgebra

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3iSign (s : Bool) : TreeR QStar := if s then 𝟙 else -𝟙

def p3iResponseBit (n m i : TreeN) : Bool := p3iCutMask n i == p3iCutMask m i

def p3iCrossMask (n m i : TreeN) : Bool :=
  let k := (p3gPairAddress i).1
  !(p3iResponseBit n m (p3gTwice k) == p3iResponseBit n m (TreeN.succ (p3gTwice k)))

private theorem p3i_sign_product (s t : Bool) (a : TreeR QStar) : p3iSign s * (p3iSign t * a) = p3iSign (s == t) * a := by
  cases s <;> cases t <;> simp only [p3iSign, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true, one_mul, neg_mul, neg_neg]

private theorem p3i_defect_even (s t : Bool) (a : TreeR QStar) :
    -(p3iSign t * a) + -(p3iSign s * -a) = omegaRealTwo * -(p3iSign t * (if !(s == t) then a else 𝟘)) := by
  cases s <;> cases t <;> simp only [p3iSign, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.not_false, one_mul, neg_mul, neg_neg, neg_zero, mul_zero, add_neg_cancel, neg_add_cancel, omegaRealTwo_mul_eq_add]

private theorem p3i_defect_odd (s t : Bool) (a : TreeR QStar) :
    p3iSign s * a + -(p3iSign t * a) = omegaRealTwo * (p3iSign s * (if !(s == t) then a else 𝟘)) := by
  cases s <;> cases t <;> simp only [p3iSign, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.not_false, one_mul, neg_mul, neg_neg, mul_zero, add_neg_cancel, neg_add_cancel, omegaRealTwo_mul_eq_add]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "E" => p3hPairE o b x ρ

theorem p3i_coeff_add (A B : H) (i : TreeN) : c (A₊ A B) i = c A i + c B i := by
  unfold p3iPairCoefficient
  rw [p3h_pair_realize_add,omegaHaarCompletion_pair_add_right]

theorem p3i_coeff_neg (A : H) (i : TreeN) : c (A₋ A) i = -c A i := by
  unfold p3iPairCoefficient
  rw [p3h_pair_realize_neg,omegaHaarCompletion_pair_neg_right]

theorem p3i_coeff_scale (r : TreeR QStar) (A : H) (i : TreeN) : c (Aₛ r A) i = r*c A i := by
  unfold p3iPairCoefficient
  rw [p3h_pair_realize_scale,omegaHaarCompletion_pair_scale_right]

def p3iPairReflection (n : TreeN) (A : H) : H := A₊ (Aₛ omegaRealTwo (M (p3iCutMask n) A)) (A₋ A)

theorem p3i_pair_reflection_realize (n : TreeN) (A : H) : R (p3iPairReflection o b x ρ n A) =
    omegaHaarCompletion_reflection o (r249Deep o b (b+n) (x::ρ)) (R A) := by
  unfold p3iPairReflection omegaHaarCompletion_reflection omegaHaarCompletion_difference
  rw [p3h_pair_realize_add,p3h_pair_realize_scale,p3h_pair_realize_neg,← p3i_stage_realizes_cut o b x ρ n A]

theorem p3i_pair_reflection_coeff (n : TreeN) (A : H) (i : TreeN) : c (p3iPairReflection o b x ρ n A) i = p3iSign (p3iCutMask n i) * c A i := by
  unfold p3iPairReflection
  rw [p3i_coeff_add,p3i_coeff_scale,p3i_coeff_neg,p3i_pair_mask_coeff]
  cases p3iCutMask n i with
  | false => change omegaRealTwo * 𝟘 + -c A i = -𝟙 * c A i; rw [mul_zero,zero_add,neg_mul,one_mul]
  | true => change omegaRealTwo * c A i + -c A i = 𝟙 * c A i; rw [omegaRealTwo_mul_eq_add,one_mul,add_assoc,add_neg_cancel,add_zero]

def p3iPairResponse (n m : TreeN) (A : H) : H := p3iPairReflection o b x ρ n (p3iPairReflection o b x ρ m A)

theorem p3i_pair_response_realize (n m : TreeN) (A : H) : R (p3iPairResponse o b x ρ n m A) =
    omegaHaarCompletion_responseStep o (r249Deep o b (b+n) (x::ρ)) (r249Deep o b (b+m) (x::ρ)) (R A) := by
  unfold p3iPairResponse omegaHaarCompletion_responseStep
  rw [p3i_pair_reflection_realize,p3i_pair_reflection_realize]

theorem p3i_pair_response_coeff (n m : TreeN) (A : H) (i : TreeN) : c (p3iPairResponse o b x ρ n m A) i = p3iSign (p3iResponseBit n m i) * c A i := by
  unfold p3iPairResponse
  rw [p3i_pair_reflection_coeff,p3i_pair_reflection_coeff,p3i_sign_product] <;> rfl

theorem p3i_pair_response_isometry (n m : TreeN) (A B : H) : E (p3iPairResponse o b x ρ n m A) (p3iPairResponse o b x ρ n m B) = E A B := by
  unfold p3hPairE
  rw [p3i_pair_response_realize,p3i_pair_response_realize,omegaHaarCompletion_responseStep_pair]

theorem p3i_pair_response_inverse (n m : TreeN) (A : H) : p3iPairResponse o b x ρ m n (p3iPairResponse o b x ρ n m A) = A := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3i_pair_response_realize,p3i_pair_response_realize,omegaHaarCompletion_responseStep_inverse]

def p3iPairCommutator (n m : TreeN) (A : H) : H := A₊ (J (p3iPairResponse o b x ρ n m A)) (A₋ (p3iPairResponse o b x ρ n m (J A)))

theorem p3i_pair_commutator_mask (n m : TreeN) (A : H) : p3iPairCommutator o b x ρ n m A =
    Aₛ omegaRealTwo (J (p3iPairResponse o b x ρ n m (M (p3iCrossMask n m) A))) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (p3iPairCommutator o b x ρ n m A) i = c (Aₛ omegaRealTwo (J (p3iPairResponse o b x ρ n m (M (p3iCrossMask n m) A)))) i
  unfold p3iPairCommutator
  rw [p3i_coeff_add,p3i_coeff_neg,p3i_coeff_scale]
  rcases p3i_index_cases i with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [p3i_pair_J_even,p3i_pair_response_coeff,p3i_pair_response_coeff,p3i_pair_J_even,
      p3i_pair_J_even,p3i_pair_response_coeff,p3i_pair_mask_coeff]
    unfold p3iCrossMask
    rw [p3g_address_odd]
    exact p3i_defect_even _ _ _
  · rw [p3i_pair_J_odd,p3i_pair_response_coeff,p3i_pair_response_coeff,p3i_pair_J_odd,
      p3i_pair_J_odd,p3i_pair_response_coeff,p3i_pair_mask_coeff]
    unfold p3iCrossMask
    rw [p3g_address_even]
    exact p3i_defect_odd _ _ _

theorem p3i_pair_commutator_energy (n m : TreeN) (A : H) : E (p3iPairCommutator o b x ρ n m A) (p3iPairCommutator o b x ρ n m A) =
    (omegaRealTwo * omegaRealTwo) * E (M (p3iCrossMask n m) A) (M (p3iCrossMask n m) A) := by
  rw [p3i_pair_commutator_mask]
  let X := J (p3iPairResponse o b x ρ n m (M (p3iCrossMask n m) A))
  change E (Aₛ omegaRealTwo X) (Aₛ omegaRealTwo X) = _
  have he : E (Aₛ omegaRealTwo X) (Aₛ omegaRealTwo X) = (omegaRealTwo * omegaRealTwo) * E X X := by
    unfold p3hPairE
    rw [p3h_pair_realize_scale,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc]
  rw [he]
  unfold X
  rw [p3h_pair_J_isometry,p3i_pair_response_isometry]

theorem p3i_even_response_complex_linear_J (n m : TreeN) (A : H) : J (p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) A) = p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) (J A) := by
  have hs (k : TreeN) : p3iResponseBit (p3gTwice n) (p3gTwice m) (p3gTwice k) = p3iResponseBit (p3gTwice n) (p3gTwice m) (TreeN.succ (p3gTwice k)) := by
    unfold p3iResponseBit
    rw [p3i_even_cut_mask n k,p3i_even_cut_mask m k]
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (J (p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) A)) i = c (p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) (J A)) i
  rcases p3i_index_cases i with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [p3i_pair_J_even,p3i_pair_response_coeff,p3i_pair_response_coeff,p3i_pair_J_even,hs k,mul_neg]
  · rw [p3i_pair_J_odd,p3i_pair_response_coeff,p3i_pair_response_coeff,p3i_pair_J_odd,hs k]

theorem p3i_pair_response_add (n m : TreeN) (A B : H) : p3iPairResponse o b x ρ n m (A₊ A B) = A₊ (p3iPairResponse o b x ρ n m A) (p3iPairResponse o b x ρ n m B) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (p3iPairResponse o b x ρ n m (A₊ A B)) i = c (A₊ (p3iPairResponse o b x ρ n m A) (p3iPairResponse o b x ρ n m B)) i
  rw [p3i_pair_response_coeff,p3i_coeff_add,p3i_coeff_add,p3i_pair_response_coeff,p3i_pair_response_coeff,left_distrib]

theorem p3i_pair_response_scale (n m : TreeN) (r : TreeR QStar) (A : H) : p3iPairResponse o b x ρ n m (Aₛ r A) = Aₛ r (p3iPairResponse o b x ρ n m A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (p3iPairResponse o b x ρ n m (Aₛ r A)) i = c (Aₛ r (p3iPairResponse o b x ρ n m A)) i
  rw [p3i_pair_response_coeff,p3i_coeff_scale,p3i_coeff_scale,p3i_pair_response_coeff,mul_left_comm]

theorem p3i_even_response_complex_scale (n m : TreeN) (z : r173RotationCoord) (A : H) :
    p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) (p3hPairComplexScale o b x ρ z A) =
      p3hPairComplexScale o b x ρ z (p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) A) := by
  unfold p3hPairComplexScale
  rw [p3i_pair_response_add,p3i_pair_response_scale,p3i_pair_response_scale,← p3i_even_response_complex_linear_J]

theorem p3i_even_response_hermitian (n m : TreeN) (A B : H) :
    p3hHermitian o b x ρ (p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) A) (p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) B) = p3hHermitian o b x ρ A B := by
  unfold p3hHermitian
  apply Prod.ext
  · exact p3i_pair_response_isometry o b x ρ _ _ A B
  · change E (J (p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) A)) (p3iPairResponse o b x ρ (p3gTwice n) (p3gTwice m) B) = E (J A) B
    rw [p3i_even_response_complex_linear_J,p3i_pair_response_isometry]

theorem p3i_pair_mask_unit_fixed (s : TreeN → Bool) (i : TreeN) (hs : s i = true) : M s (p3iPairUnit o b x ρ i) = p3iPairUnit o b x ρ i := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro j
  change c (M s (p3iPairUnit o b x ρ i)) j = c (p3iPairUnit o b x ρ i) j
  rw [p3i_pair_mask_coeff]
  by_cases hj : j = i
  · subst j; rw [hs]; rfl
  · unfold p3iPairCoefficient
    rw [p3i_pair_unit_realize,p3f_unit_increment_pair_distinct o b (x::ρ) j i hj]
    cases s j <;> rfl

theorem p3i_pair_commutator_witness (n m i : TreeN) (hs : p3iCrossMask n m i = true) :
    E (p3iPairCommutator o b x ρ n m (p3iPairUnit o b x ρ i)) (p3iPairCommutator o b x ρ n m (p3iPairUnit o b x ρ i)) = omegaRealTwo * omegaRealTwo := by
  rw [p3i_pair_commutator_energy,p3i_pair_mask_unit_fixed o b x ρ _ i hs,p3i_pair_unit_energy,mul_one]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3iSign
#print axioms LocalStar.Rootless.p3iResponseBit
#print axioms LocalStar.Rootless.p3iCrossMask
#print axioms LocalStar.Rootless.p3i_coeff_add
#print axioms LocalStar.Rootless.p3i_coeff_neg
#print axioms LocalStar.Rootless.p3i_coeff_scale
#print axioms LocalStar.Rootless.p3iPairReflection
#print axioms LocalStar.Rootless.p3i_pair_reflection_realize
#print axioms LocalStar.Rootless.p3i_pair_reflection_coeff
#print axioms LocalStar.Rootless.p3iPairResponse
#print axioms LocalStar.Rootless.p3i_pair_response_realize
#print axioms LocalStar.Rootless.p3i_pair_response_coeff
#print axioms LocalStar.Rootless.p3i_pair_response_isometry
#print axioms LocalStar.Rootless.p3i_pair_response_inverse
#print axioms LocalStar.Rootless.p3iPairCommutator
#print axioms LocalStar.Rootless.p3i_pair_commutator_mask
#print axioms LocalStar.Rootless.p3i_pair_commutator_energy
#print axioms LocalStar.Rootless.p3i_even_response_complex_linear_J
#print axioms LocalStar.Rootless.p3i_pair_response_add
#print axioms LocalStar.Rootless.p3i_pair_response_scale
#print axioms LocalStar.Rootless.p3i_even_response_complex_scale
#print axioms LocalStar.Rootless.p3i_even_response_hermitian
#print axioms LocalStar.Rootless.p3i_pair_mask_unit_fixed
#print axioms LocalStar.Rootless.p3i_pair_commutator_witness
