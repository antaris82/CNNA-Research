import Phase3_0015.FullCouplingObstruction
import Phase3_0008.PairSpace
import Phase3_0004.ChainGeometry
import Phase3_0006.ChainHilbert
import Phase3_0009.ProjectionLimits
import Phase3_0009.PairDynamics
import Phase3_0008.PairSpaceLaws
import Phase3_0013.OrderedPair
import Foundation.RealListSums
import Rootless_Global.G554HaarCompletionScalarPairing

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "u" => p3iPairUnit o b x ρ
local notation "s" => p3fUnitScale b (x::ρ)
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "S" => p3hPairScale o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "w" => p3oRawWeight b (x::ρ)
local notation "J" => p3hPairJ o b x ρ

def p3oRawUnitFactor (i : TreeN) : TreeR QStar := s i*d i

theorem p3o_raw_unit_factor_square (i : TreeN) : p3oRawUnitFactor b x ρ i*p3oRawUnitFactor b x ρ i = d i := by
  unfold p3oRawUnitFactor
  rw [mul_mul_mul_comm,← mul_assoc,p3f_unit_scale_certificate,one_mul]

def p3oPairRawUnit (i : TreeN) : V := S (p3oRawUnitFactor b x ρ i) (u i)

theorem p3o_pair_raw_unit_realize (i : TreeN) : R (p3oPairRawUnit o b x ρ i) = D i := by
  unfold p3oPairRawUnit p3oRawUnitFactor
  rw [p3h_pair_realize_scale,p3i_pair_unit_realize]
  unfold p3fUnitIncrement
  rw [omegaHaarCompletion_scale_mul,mul_right_comm,p3f_unit_scale_certificate,omegaHaarCompletion_scale_one]

theorem p3o_pair_skew_scalar (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (a : TreeR QStar) (A : V) : T (S a A) = S a (T A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T (S a A)) i = c (S a (T A)) i
  have h (B : V) : c (T B) i = -E (T (u i)) B := by
    rw [p3m_coeff_pair,hs,neg_neg]
  rw [h,p3i_coeff_scale,h,p3h_pair_E_scale_right,mul_neg]

theorem p3o_pair_raw_transfer (T : V → V) (hs : ∀ a A, T (S a A) = S a (T A)) (i j : TreeN) :
    E (p3oPairRawUnit o b x ρ j) (T (p3oPairRawUnit o b x ρ i)) =
      (p3oRawUnitFactor b x ρ i*p3oRawUnitFactor b x ρ j)*c (T (u i)) j := by
  unfold p3oPairRawUnit
  rw [hs,p3m_pair_scale_left,p3h_pair_E_scale_right,← mul_assoc,mul_comm (p3oRawUnitFactor b x ρ j),p3m_coeff_pair]

theorem p3o_pair_raw_square (T : V → V) (hs : ∀ a A, T (S a A) = S a (T A)) (i j : TreeN) :
    let v := E (p3oPairRawUnit o b x ρ j) (T (p3oPairRawUnit o b x ρ i))
    v*v = w i j * (c (T (u i)) j*c (T (u i)) j) := by
  dsimp only
  rw [p3o_pair_raw_transfer o b x ρ T hs i j,mul_mul_mul_comm,mul_mul_mul_comm (p3oRawUnitFactor b x ρ i) (p3oRawUnitFactor b x ρ j) (p3oRawUnitFactor b x ρ i) (p3oRawUnitFactor b x ρ j),
    p3o_raw_unit_factor_square,p3o_raw_unit_factor_square,← TreeR.ofQ_mul] <;> rfl

def p3oPairRawScore (I : List TreeN) (T : V → V) : TreeR QStar :=
  SComplex.sumRL I (fun i => SComplex.sumRL I (fun j =>
    let v := E (p3oPairRawUnit o b x ρ j) (T (p3oPairRawUnit o b x ρ i))
    v*v))

def p3oPairWeightedScore (I : List TreeN) (T : V → V) : TreeR QStar :=
  SComplex.sumRL I (fun i => SComplex.sumRL I (fun j => w i j * (c (T (u i)) j*c (T (u i)) j)))

theorem p3o_pair_score_eq (I : List TreeN) (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) :
    p3oPairRawScore o b x ρ I T = p3oPairWeightedScore o b x ρ I T := by
  unfold p3oPairRawScore p3oPairWeightedScore
  apply SComplex.sumRL_congr
  intro i hi
  apply SComplex.sumRL_congr
  intro j hj
  exact p3o_pair_raw_square o b x ρ T (p3o_pair_skew_scalar o b x ρ T hs) i j

theorem p3o_J_raw_score (I : List TreeN) : p3oPairRawScore o b x ρ I J = p3oPairWeightedScore o b x ρ I J :=
  p3o_pair_score_eq o b x ρ I J (p3h_pair_J_skew o b x ρ)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3oRawUnitFactor
#print axioms LocalStar.Rootless.p3o_raw_unit_factor_square
#print axioms LocalStar.Rootless.p3oPairRawUnit
#print axioms LocalStar.Rootless.p3o_pair_raw_unit_realize
#print axioms LocalStar.Rootless.p3o_pair_skew_scalar
#print axioms LocalStar.Rootless.p3o_pair_raw_transfer
#print axioms LocalStar.Rootless.p3o_pair_raw_square
#print axioms LocalStar.Rootless.p3oPairRawScore
#print axioms LocalStar.Rootless.p3oPairWeightedScore
#print axioms LocalStar.Rootless.p3o_pair_score_eq
#print axioms LocalStar.Rootless.p3o_J_raw_score
