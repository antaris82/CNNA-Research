import Phase3_0015.PairQuadraticScore
import Phase3_0007.ChainCoordinates
import Phase3_0014.BandwidthSelection
import Phase3_0010.DiagonalObstruction
import Phase3_0009.ProjectionLimits
import Rootless_Global.G0j40PinnedRealEnergyAlgebra
import Rootless_Global.G598HaarHalfAnglePlane
import Foundation.RealListSums

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "S" => SComplex.sumRL
local notation "half" => TreeR.ofQ (eps (K := QStar) TreeN.one)

def p3pHalfRawScore (I : List TreeN) (T : V → V) : TreeR QStar := half * p3oPairRawScore o b x ρ I T

def p3pHalfWeightedScore (I : List TreeN) (T : V → V) : TreeR QStar := half * p3oPairWeightedScore o b x ρ I T

theorem p3p_half_score_eq (I : List TreeN) (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) :
    p3pHalfRawScore o b x ρ I T = p3pHalfWeightedScore o b x ρ I T := by
  unfold p3pHalfRawScore p3pHalfWeightedScore
  rw [p3o_pair_score_eq o b x ρ I T hs]

theorem p3p_half_score_double (I : List TreeN) (T : V → V) :
    omegaRealTwo * p3pHalfWeightedScore o b x ρ I T = p3oPairWeightedScore o b x ρ I T := by
  unfold p3pHalfWeightedScore
  rw [← mul_assoc,r165Two_half,one_mul]

def p3pTransfer (T : V → V) (i j : TreeN) : TreeR QStar := c (T (u i)) j * c (T (u i)) j

theorem p3p_transfer_nonneg (T : V → V) (i j : TreeN) : 𝟘 ≤ p3pTransfer o b x ρ T i j :=
  omegaReal_square_nonneg _

theorem p3p_transfer_symm (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) (i j : TreeN) :
    p3pTransfer o b x ρ T i j = p3pTransfer o b x ρ T j i := by
  unfold p3pTransfer
  rw [p3n_skew_coeff o b x ρ T hs i j,neg_mul_neg]

theorem p3p_transfer_diagonal (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) (i : TreeN) :
    p3pTransfer o b x ρ T i i = 𝟘 := by
  unfold p3pTransfer
  rw [p3n_skew_diagonal o b x ρ T hs,zero_mul]

theorem p3p_transfer_column_bound (T : V → V) (hi : ∀ A, E (T A) (T A) ≤ E A A)
    (I : List TreeN) (hI : NodupL I) (i : TreeN) : S I (p3pTransfer o b x ρ T i) ≤ 𝟙 := by
  have hb := p3g_bessel o b x ρ I hI (R (T (u i)))
  change S I (p3pTransfer o b x ρ T i) ≤ E (T (u i)) (T (u i)) at hb
  have h := hi (u i)
  rw [p3i_pair_unit_energy] at h
  exact TreeR.le_trans hb h

def p3pRectangle (T : V → V) (I K : List TreeN) : TreeR QStar := S I (fun i => S K (p3pTransfer o b x ρ T i))

theorem p3p_rectangle_swap (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) (I K : List TreeN) :
    p3pRectangle o b x ρ T I K = p3pRectangle o b x ρ T K I := by
  unfold p3pRectangle
  rw [SComplex.sumRL_swap (p3pTransfer o b x ρ T) K I]
  apply SComplex.sumRL_congr
  intro j hj
  apply SComplex.sumRL_congr
  intro i hi
  exact p3p_transfer_symm o b x ρ T hs i j

theorem p3p_rectangle_column_bound (T : V → V) (hi : ∀ A, E (T A) (T A) ≤ E A A)
    (I K : List TreeN) (hK : NodupL K) : p3pRectangle o b x ρ T I K ≤ S I (fun _ => 𝟙) := by
  unfold p3pRectangle
  apply SComplex.sumRL_le
  intro i hi'
  exact p3p_transfer_column_bound o b x ρ T hi K hK i

theorem p3p_rectangle_row_bound (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (I K : List TreeN) (hI : NodupL I) :
    p3pRectangle o b x ρ T I K ≤ S K (fun _ => 𝟙) := by
  rw [p3p_rectangle_swap o b x ρ T hs I K]
  exact p3p_rectangle_column_bound o b x ρ T hi K I hI

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pHalfRawScore
#print axioms LocalStar.Rootless.p3pHalfWeightedScore
#print axioms LocalStar.Rootless.p3p_half_score_eq
#print axioms LocalStar.Rootless.p3p_half_score_double
#print axioms LocalStar.Rootless.p3pTransfer
#print axioms LocalStar.Rootless.p3p_transfer_nonneg
#print axioms LocalStar.Rootless.p3p_transfer_symm
#print axioms LocalStar.Rootless.p3p_transfer_diagonal
#print axioms LocalStar.Rootless.p3p_transfer_column_bound
#print axioms LocalStar.Rootless.p3pRectangle
#print axioms LocalStar.Rootless.p3p_rectangle_swap
#print axioms LocalStar.Rootless.p3p_rectangle_column_bound
#print axioms LocalStar.Rootless.p3p_rectangle_row_bound
