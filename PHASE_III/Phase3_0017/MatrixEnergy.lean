import Phase3_0017.ConditionalOptimality
import Phase3_0012.Compression
import ConsolidatedR61.HaarCauchySchwarz
import Foundation.RealListSums

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
local notation "S" => SComplex.sumRL

def p3qVectorSquare (I : List TreeN) (v : TreeN → TreeR QStar) : TreeR QStar := S I (fun i => v i*v i)

def p3qMatrixAction (I : List TreeN) (A : TreeN → TreeN → TreeR QStar) (v : TreeN → TreeR QStar) (i : TreeN) : TreeR QStar :=
  S I (fun j => A i j*v j)

def p3qFiniteContraction (I : List TreeN) (A : TreeN → TreeN → TreeR QStar) : Prop :=
  ∀ v, p3qVectorSquare I (p3qMatrixAction I A v) ≤ p3qVectorSquare I v

theorem p3q_matrix_row_cauchy (I : List TreeN) (A : TreeN → TreeN → TreeR QStar) (v : TreeN → TreeR QStar) (i : TreeN) :
    p3qMatrixAction I A v i*p3qMatrixAction I A v i ≤ p3qVectorSquare I (A i)*p3qVectorSquare I v :=
  r61C_sumRL_cauchySchwarz (A i) v I

theorem p3q_matrix_action_bound (I : List TreeN) (A : TreeN → TreeN → TreeR QStar) (v : TreeN → TreeR QStar) (e : TreeR QStar)
    (h : ∀ i j, InL i I → InL j I → A i j*A i j ≤ e) :
    p3qVectorSquare I (p3qMatrixAction I A v) ≤ (S I (fun _ => S I (fun _ => e)))*p3qVectorSquare I v := by
  have hn : 𝟘 ≤ p3qVectorSquare I v := SComplex.sumRL_nonneg I (fun i _ => omegaReal_square_nonneg (v i))
  have h1 : p3qVectorSquare I (p3qMatrixAction I A v) ≤ S I (fun i => p3qVectorSquare I (A i)*p3qVectorSquare I v) := SComplex.sumRL_le I (fun i _ => p3q_matrix_row_cauchy I A v i)
  have h2 : S I (fun i => p3qVectorSquare I (A i)*p3qVectorSquare I v) ≤ S I (fun _ => S I (fun _ => e)*p3qVectorSquare I v) := by
    apply SComplex.sumRL_le
    intro i hi
    have hb : p3qVectorSquare I (A i) ≤ S I (fun _ => e) := SComplex.sumRL_le I (fun j hj => h i j hi hj)
    rw [mul_comm (p3qVectorSquare I (A i)),mul_comm (S I (fun _ => e))]
    exact TreeR.mul_le_mul_of_nonneg_left hn hb
  have h3 : S I (fun _ => S I (fun _ => e)*p3qVectorSquare I v) = (S I (fun _ => S I (fun _ => e)))*p3qVectorSquare I v := by
    rw [mul_comm (S I (fun _ => S I (fun _ => e))),← SComplex.sumRL_mul_left]
    apply SComplex.sumRL_congr
    intro _ _
    exact mul_comm _ _
  rw [← h3]; exact TreeR.le_trans h1 h2

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "L" => p3lPairSum o b x ρ

def p3qActualMatrix (T : V → V) (i j : TreeN) : TreeR QStar := c (T (u j)) i

theorem p3q_matrix_sum_energy (I : List TreeN) (hI : NodupL I) (v : TreeN → TreeR QStar) : E (L v I) (L v I) = p3qVectorSquare I v := by
  unfold p3hPairE p3qVectorSquare
  rw [p3l_pair_sum_realize]
  exact p3f_unit_sum_pair o b x ρ I hI v v

theorem p3q_matrix_action_realizes (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (I : List TreeN) (v : TreeN → TreeR QStar) (i : TreeN) :
    c (T (L v I)) i = p3qMatrixAction I (p3qActualMatrix o b x ρ T) v i := by
  have h (A : V) : c (T A) i = -E (T (u i)) A := by rw [p3m_coeff_pair,hs,neg_neg]
  rw [h]
  unfold p3hPairE p3qMatrixAction p3qActualMatrix
  rw [p3l_pair_sum_realize,p3b_finite_linear_sum_pair,← SComplex.sumRL_neg]
  apply SComplex.sumRL_congr
  intro j _
  try dsimp only
  rw [omegaHaarCompletion_pair_comm o (R (T (u i)))]
  change -(v j*c (T (u i)) j) = c (T (u j)) i*v j
  rw [p3n_skew_coeff o b x ρ T hs i j,mul_neg,neg_neg,mul_comm]

theorem p3q_matrix_contraction (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (I : List TreeN) (hI : NodupL I) : p3qFiniteContraction I (p3qActualMatrix o b x ρ T) := by
  intro v
  have hb := p3g_bessel o b x ρ I hI (R (T (L v I)))
  change S I (fun i => c (T (L v I)) i*c (T (L v I)) i) ≤ E (T (L v I)) (T (L v I)) at hb
  have he : p3qVectorSquare I (p3qMatrixAction I (p3qActualMatrix o b x ρ T) v) = S I (fun i => c (T (L v I)) i*c (T (L v I)) i) := by
    unfold p3qVectorSquare
    apply SComplex.sumRL_congr
    intro i _
    rw [p3q_matrix_action_realizes o b x ρ T hs I v i]
  rw [he,← p3q_matrix_sum_energy o b x ρ I hI v]
  exact TreeR.le_trans hb (hi (L v I))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3qVectorSquare
#print axioms LocalStar.Rootless.p3qMatrixAction
#print axioms LocalStar.Rootless.p3qFiniteContraction
#print axioms LocalStar.Rootless.p3q_matrix_row_cauchy
#print axioms LocalStar.Rootless.p3q_matrix_action_bound
#print axioms LocalStar.Rootless.p3qActualMatrix
#print axioms LocalStar.Rootless.p3q_matrix_sum_energy
#print axioms LocalStar.Rootless.p3q_matrix_action_realizes
#print axioms LocalStar.Rootless.p3q_matrix_contraction
