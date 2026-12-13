import Phase3_0026.PlaneConjugation
import Phase3_0012.Compression
import Phase3_0015.PairQuadraticScore
import Phase3_0008.PairSpaceLaws
import Phase3_0009.PairDynamics
import Phase3_0013.OrderedPair

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "O" => p3hPairZero o b x ρ
local notation "T" => p3zConjugatedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "F" => (fun n => p3gPrefix (p3gTwice n))

theorem p3z_skew_add (S : V → V) (hs : ∀ A B, E (S A) B = -E A (S B)) (A B : V) :
    S (A₊ A B) = A₊ (S A) (S B) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (S (A₊ A B)) i = c (A₊ (S A) (S B)) i
  have h (C : V) : c (S C) i = -E (S (u i)) C := by rw [p3m_coeff_pair,hs,neg_neg]
  rw [h,p3i_coeff_add,h,h,p3h_pair_E_add_right,neg_add]

theorem p3z_skew_neg (S : V → V) (hs : ∀ A B, E (S A) B = -E A (S B)) (A : V) : S (A₋ A) = A₋ (S A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (S (A₋ A)) i = c (A₋ (S A)) i
  have h (C : V) : c (S C) i = -E (S (u i)) C := by rw [p3m_coeff_pair,hs,neg_neg]
  rw [h,p3i_coeff_neg,h,p3z_pair_neg_right]

theorem p3z_skew_zero (S : V → V) (hs : ∀ A B, E (S A) B = -E A (S B)) : S O = O := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (S O) i = c O i
  have h : c (S O) i = -E (S (u i)) O := by rw [p3m_coeff_pair,hs,neg_neg]
  rw [h,p3m_coeff_pair]
  unfold p3hPairE
  rw [p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right,neg_zero]

private theorem p3z_difference_realizes (A B : V) : R (A₊ A (A₋ B)) = omegaHaarCompletion_difference o (R A) (R B) := by
  unfold omegaHaarCompletion_difference
  rw [p3h_pair_realize_add,p3h_pair_realize_neg]

theorem p3z_conjugated_distance (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (A B : V) :
    δ (R (T i j a d A)) (R (T i j a d B)) = δ (R A) (R B) := by
  let S := T i j a d
  have hs := p3z_conjugated_skew o b x ρ i j a d
  change δ (R (S A)) (R (S B)) = δ (R A) (R B)
  unfold r73HaarSqDist
  rw [← p3z_difference_realizes o b x ρ (S A) (S B),← p3z_skew_neg o b x ρ S hs,
    ← p3z_skew_add o b x ρ S hs,← p3z_difference_realizes o b x ρ A B,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  exact p3z_conjugated_pair o b x ρ i j h a d hd _ _

def p3zConjugatedResponseExpr (i j : TreeN) (a d : TreeR QStar) (n : TreeN) : R181ResponseExpr :=
  p3lCompressionExpr o b x ρ (T i j a d) (F n) (F n)

theorem p3z_conjugated_response_strong (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (A : V) :
    OmegaHaarCompletionConverges o (fun n => r181ResponseEval o (p3zConjugatedResponseExpr o b x ρ i j a d n) (R A)) (R (T i j a d A)) := by
  unfold p3zConjugatedResponseExpr
  let S := T i j a d
  have hs := p3z_conjugated_skew o b x ρ i j a d
  apply p3l_compression_strong o b x ρ S (p3z_skew_zero o b x ρ S hs) (p3z_skew_add o b x ρ S hs)
    (p3o_pair_skew_scalar o b x ρ S hs) 𝟙
  intro B C
  change δ (R (T i j a d B)) (R (T i j a d C)) ≤ 𝟙*δ (R B) (R C)
  rw [p3z_conjugated_distance o b x ρ i j h a d hd,one_mul]
  exact TreeR.le_refl _

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3z_skew_add
#print axioms LocalStar.Rootless.p3z_skew_neg
#print axioms LocalStar.Rootless.p3z_skew_zero
#print axioms LocalStar.Rootless.p3z_conjugated_distance
#print axioms LocalStar.Rootless.p3zConjugatedResponseExpr
#print axioms LocalStar.Rootless.p3z_conjugated_response_strong
