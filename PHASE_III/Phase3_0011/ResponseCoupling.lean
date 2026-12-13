import Phase3_0010.LimitInSpan
import Phase3_0009.ProjectionLimits
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import Rootless_Global.G569HaarAngleCompression
import TreeAnalysis.ApartnessStrength
import Phase3_0002.Arity
import Phase3_0002.ArityChain
import Phase3_0004.ChainGeometry
import Phase3_0006.ChainHilbert
import Phase3_0007.ChainCoordinates
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Phase3_0008.PairedAlgebra
import Phase3_0009.ProperSubspace
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G551HaarCompletionReminimization
import Rootless_Global.G553HaarCompletionRealScaling
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "U" => r249Eta o b (x::ρ)
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "s" => p3fUnitScale b (x::ρ)
local notation "Q" => p3dProjector o b (x::ρ)
local notation "P" => omegaHaarCompletion_reminimize o (r249Base o b)
local notation "Δ" => omegaHaarCompletion_difference o
local notation "S" => omegaHaarCompletion_scale o
local notation "E" => omegaHaarCompletion_pair o
local notation "Y" => p3dStage o b (x::ρ)

def p3kLambdaGap (n : TreeN) : QStar :=
  r249Lambda b (b+TreeN.succ n) (Word.depth (x::ρ)) + -r249Lambda b (b+n) (Word.depth (x::ρ))

theorem p3k_gap_pos (n : TreeN) : (𝟘 : QStar) < p3kLambdaGap b x ρ n := by
  have h := TOField.add_lt_add_right (-r249Lambda b (b+n) (Word.depth (x::ρ)))
    (p3b_lambda_strict_mono b (b+n) (b+TreeN.succ n) (TreeN.add_lt_add_left b (TreeN.lt_succ_self n)) x ρ)
  rw [add_neg_cancel] at h
  exact h

def p3kBirthProjection (n : TreeN) (X : H) : H := Δ (Q (TreeN.succ n) X) (Q n X)

theorem p3k_birth_on_ancestor (n : TreeN) : p3kBirthProjection o b x ρ n U = D n := rfl

theorem p3k_birth_scale (n : TreeN) (r : TreeR QStar) (X : H) :
    p3kBirthProjection o b x ρ n (S r X) = S r (p3kBirthProjection o b x ρ n X) := by
  apply omegaHaarCompletion_pair_ext o
  intro Z
  unfold p3kBirthProjection p3dProjector
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
    left_distrib,mul_neg]

theorem p3k_base_on_stage (n : TreeN) : P (Y n) = S (TreeR.ofQ (r249Lambda b (b+n) (Word.depth (x::ρ)))) U := by
  have h := r249_eta_eigen o b (b+n) (TreeN.le_add b n) (x::ρ)
  unfold omegaHaarAngle at h
  rw [r249_eta_fixed] at h
  exact h

theorem p3k_base_on_increment (n : TreeN) : P (D n) = S (TreeR.ofQ (p3kLambdaGap b x ρ n)) U := by
  have h : P (D n) = Δ (P (Y (TreeN.succ n))) (P (Y n)) := omegaHaarCompletion_reminimize_difference o _ _ _
  rw [p3k_base_on_stage,p3k_base_on_stage] at h
  rw [h]
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right]
  unfold p3kLambdaGap
  rw [TreeR.ofQ_add,TreeR.ofQ_neg,right_distrib,neg_mul]

theorem p3k_base_on_unit (n : TreeN) : P (e n) = S (s n * TreeR.ofQ (p3kLambdaGap b x ρ n)) U := by
  unfold p3fUnitIncrement
  rw [omegaHaarCompletion_reminimize_scale,p3k_base_on_increment,omegaHaarCompletion_scale_mul]

theorem p3k_birth_on_realized (n : TreeN) (A : V) : p3kBirthProjection o b x ρ n (R A) = S (E (e n) (R A)) (e n) := by
  unfold p3kBirthProjection
  rw [p3i_stage_is_coordinate_projection,p3i_stage_is_coordinate_projection]
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  change E Z (omegaHaarCompletion_add o (S (E (e n) (R A)) (e n)) (p3gFiniteProjection o b (x::ρ) (p3gPrefix n) (R A))) +
    -E Z (p3gFiniteProjection o b (x::ρ) (p3gPrefix n) (R A)) = _
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,CRing.add_sub_cancel_right]

def p3kSandwich (j i : TreeN) (X : H) : H := p3kBirthProjection o b x ρ j (P (p3kBirthProjection o b x ρ i X))

theorem p3k_sandwich_realized (j i : TreeN) (A : V) :
    p3kSandwich o b x ρ j i (R A) = S (E (e i) (R A) * (s i * TreeR.ofQ (p3kLambdaGap b x ρ i))) (D j) := by
  unfold p3kSandwich
  rw [p3k_birth_on_realized,omegaHaarCompletion_reminimize_scale,p3k_base_on_unit,omegaHaarCompletion_scale_mul,
    p3k_birth_scale,p3k_birth_on_ancestor]

theorem p3k_sandwich_on_increment (j i : TreeN) :
    p3kSandwich o b x ρ j i (D i) = S (TreeR.ofQ (p3kLambdaGap b x ρ i)) (D j) := by
  unfold p3kSandwich
  have h : p3kBirthProjection o b x ρ i (D i) = D i := by
    unfold p3kBirthProjection
    rw [p3d_increment_fixed o b (x::ρ) _ _ (TreeN.lt_succ_self i),p3d_increment_killed o b (x::ρ) _ _ (TreeN.le_refl i)]
    apply omegaHaarCompletion_pair_ext o
    intro Z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  rw [h,p3k_base_on_increment,p3k_birth_scale,p3k_birth_on_ancestor]

def p3kRawMatrixUnit (j i : TreeN) (X : H) : H :=
  S (TreeR.ofQ (inv (p3kLambdaGap b x ρ i))) (p3kSandwich o b x ρ j i X)

theorem p3k_raw_matrix_unit_on_increment (j i : TreeN) : p3kRawMatrixUnit o b x ρ j i (D i) = D j := by
  unfold p3kRawMatrixUnit
  rw [p3k_sandwich_on_increment,omegaHaarCompletion_scale_mul,← TreeR.ofQ_mul,
    inv_mul_cancel' (LocalStar.ne_zero_of_pos (p3k_gap_pos b x ρ i)),TreeR.ofQ_one,omegaHaarCompletion_scale_one]

theorem p3k_raw_matrix_unit_realized (j i : TreeN) (A : V) :
    p3kRawMatrixUnit o b x ρ j i (R A) = S (E (e i) (R A) * s i) (D j) := by
  unfold p3kRawMatrixUnit
  rw [p3k_sandwich_realized,omegaHaarCompletion_scale_mul]
  apply congrArg (fun r => S r (D j))
  calc
    _ = E (e i) (R A) * (TreeR.ofQ (inv (p3kLambdaGap b x ρ i)) * (s i * TreeR.ofQ (p3kLambdaGap b x ρ i))) :=
      mul_left_comm _ _ _
    _ = _ := by
      rw [mul_left_comm (TreeR.ofQ (inv (p3kLambdaGap b x ρ i))) (s i),← TreeR.ofQ_mul,
        inv_mul_cancel' (LocalStar.ne_zero_of_pos (p3k_gap_pos b x ρ i)),TreeR.ofQ_one,mul_one]

def p3kNormalizedMatrixUnit (j i : TreeN) (X : H) : H :=
  S (s j) (S (s i * TreeR.ofQ (p3fIncrementQ b (x::ρ) i)) (p3kRawMatrixUnit o b x ρ j i X))

theorem p3k_normalized_matrix_unit_realized (j i : TreeN) (A : V) :
    p3kNormalizedMatrixUnit o b x ρ j i (R A) = S (E (e i) (R A)) (e j) := by
  unfold p3kNormalizedMatrixUnit
  rw [p3k_raw_matrix_unit_realized,omegaHaarCompletion_scale_mul o (D j) (s i * TreeR.ofQ (p3fIncrementQ b (x::ρ) i)) (E (e i) (R A) * s i)]
  have h : (s i * TreeR.ofQ (p3fIncrementQ b (x::ρ) i)) * (E (e i) (R A) * s i) = E (e i) (R A) := by
    rw [mul_comm (E (e i) (R A)) (s i),mul_mul_mul_comm,← mul_assoc,
      p3f_unit_scale_certificate b x ρ i,one_mul]
  rw [h,omegaHaarCompletion_scale_mul]
  change S (s j * E (e i) (R A)) (D j) = S (E (e i) (R A)) (S (s j) (D j))
  rw [omegaHaarCompletion_scale_mul,mul_comm (s j)]

theorem p3k_unit_scale_ne_zero (n : TreeN) : s n ≠ 𝟘 := by
  intro h
  have he := p3f_unit_scale_certificate b x ρ n
  rw [h,zero_mul,zero_mul] at he
  exact TreeR.zero_ne_one he

theorem p3k_gap_real_ne_zero (n : TreeN) : TreeR.ofQ (p3kLambdaGap b x ρ n) ≠ 𝟘 := by
  intro h
  have he : TreeR.ofQ (p3kLambdaGap b x ρ n) = TreeR.ofQ (𝟘 : QStar) := by
    rw [TreeR.ofQ_zero]; exact h
  exact LocalStar.ne_zero_of_pos (p3k_gap_pos b x ρ n) (TreeR.ofQ_injective he)

theorem p3k_base_not_invariant (n : TreeN) : ¬ p3hRealized o b x ρ (P (e n)) := by
  intro h
  obtain ⟨A,hA⟩ := (p3h_pair_realize_image o b x ρ _).2 h
  have hz := p3h_realized_residual_orthogonal o b x ρ A
  rw [hA,p3k_base_on_unit,omegaHaarCompletion_pair_scale_right] at hz
  exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (p3k_unit_scale_ne_zero b x ρ n) (p3k_gap_real_ne_zero b x ρ n))
    (p3i_residual_pair_nonzero o b x ρ) hz

theorem p3k_sandwich_unit_coupling (j i : TreeN) :
    E (e j) (p3kSandwich o b x ρ j i (e i)) ≠ 𝟘 := by
  have h := p3k_sandwich_realized o b x ρ j i (p3iPairUnit o b x ρ i)
  rw [p3i_pair_unit_realize,p3f_unit_increment_self,one_mul] at h
  rw [h,omegaHaarCompletion_pair_scale_right]
  have hd : E (e j) (D j) = s j * TreeR.ofQ (p3fIncrementQ b (x::ρ) j) := by
    unfold p3fUnitIncrement
    rw [omegaHaarCompletion_pair_scale_left,p3f_increment_pair_rational]
  rw [hd]
  have hq : TreeR.ofQ (p3fIncrementQ b (x::ρ) j) ≠ 𝟘 := by
    intro hz
    have hh : TreeR.ofQ (p3fIncrementQ b (x::ρ) j) = TreeR.ofQ (𝟘 : QStar) := by rw [TreeR.ofQ_zero]; exact hz
    exact LocalStar.ne_zero_of_pos (p3f_incrementQ_pos b x ρ j) (TreeR.ofQ_injective hh)
  exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (p3k_unit_scale_ne_zero b x ρ i) (p3k_gap_real_ne_zero b x ρ i))
    (TreeR.mul_ne_zero' (p3k_unit_scale_ne_zero b x ρ j) hq)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3kLambdaGap
#print axioms LocalStar.Rootless.p3k_gap_pos
#print axioms LocalStar.Rootless.p3kBirthProjection
#print axioms LocalStar.Rootless.p3k_birth_on_ancestor
#print axioms LocalStar.Rootless.p3k_birth_scale
#print axioms LocalStar.Rootless.p3k_base_on_stage
#print axioms LocalStar.Rootless.p3k_base_on_increment
#print axioms LocalStar.Rootless.p3k_base_on_unit
#print axioms LocalStar.Rootless.p3k_birth_on_realized
#print axioms LocalStar.Rootless.p3kSandwich
#print axioms LocalStar.Rootless.p3k_sandwich_realized
#print axioms LocalStar.Rootless.p3k_sandwich_on_increment
#print axioms LocalStar.Rootless.p3kRawMatrixUnit
#print axioms LocalStar.Rootless.p3k_raw_matrix_unit_on_increment
#print axioms LocalStar.Rootless.p3k_raw_matrix_unit_realized
#print axioms LocalStar.Rootless.p3kNormalizedMatrixUnit
#print axioms LocalStar.Rootless.p3k_normalized_matrix_unit_realized
#print axioms LocalStar.Rootless.p3k_unit_scale_ne_zero
#print axioms LocalStar.Rootless.p3k_gap_real_ne_zero
#print axioms LocalStar.Rootless.p3k_base_not_invariant
#print axioms LocalStar.Rootless.p3k_sandwich_unit_coupling
