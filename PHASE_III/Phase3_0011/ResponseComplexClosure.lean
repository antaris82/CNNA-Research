import Phase3_0011.MatrixUnits
import Phase3_0009.ProjectionLimits
import Phase3_0009.PairMasks
import Phase3_0006.ChainHilbert
import Phase3_0007.ChainCoordinates
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G553HaarCompletionRealScaling
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G556HaarCompletionProjectionGeometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "M" => p3kPairMatrixUnit o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "S" => omegaHaarCompletion_scale o
local notation "E" => omegaHaarCompletion_pair o
local notation "addH" => omegaHaarCompletion_add o
local notation "negH" => omegaHaarCompletion_neg o

def p3kPairRow (i : TreeN) (A : H) : H :=
  if (p3gPairAddress i).2 then M i (p3gTwice (p3gPairAddress i).1) A
  else A₋ (M i (TreeN.succ (p3gTwice (p3gPairAddress i).1)) A)

theorem p3k_row_even (n : TreeN) (A : H) : p3kPairRow o b x ρ (p3gTwice n) A =
    A₋ (M (p3gTwice n) (TreeN.succ (p3gTwice n)) A) := by
  unfold p3kPairRow
  rw [p3g_address_even]; rfl

theorem p3k_row_odd (n : TreeN) (A : H) : p3kPairRow o b x ρ (TreeN.succ (p3gTwice n)) A =
    M (TreeN.succ (p3gTwice n)) (p3gTwice n) A := by
  unfold p3kPairRow
  rw [p3g_address_odd]; rfl

theorem p3k_row_realize (i : TreeN) (A : H) : R (p3kPairRow o b x ρ i A) = S (E (e i) (R (J A))) (e i) := by
  have he (j l : TreeN) : R (M j l A) = S (c A l) (e j) := by
    unfold p3kPairMatrixUnit
    rw [p3h_pair_realize_scale,p3i_pair_unit_realize]
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3k_row_even,p3h_pair_realize_neg,he]
    change negH (S (c A (TreeN.succ (p3gTwice n))) (e (p3gTwice n))) = S (c (J A) (p3gTwice n)) (e (p3gTwice n))
    rw [p3i_pair_J_even]
    apply omegaHaarCompletion_pair_ext o
    intro Z
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul]
  · rw [p3k_row_odd,he]
    change S (c A (p3gTwice n)) (e (TreeN.succ (p3gTwice n))) = S (c (J A) (TreeN.succ (p3gTwice n))) (e (TreeN.succ (p3gTwice n)))
    rw [p3i_pair_J_odd]

def p3kPairRowSum (A : H) : List TreeN → H
  | [] => p3hPairZero o b x ρ
  | i::F => A₊ (p3kPairRow o b x ρ i A) (p3kPairRowSum A F)

theorem p3k_row_sum_realize (A : H) (F : List TreeN) : R (p3kPairRowSum o b x ρ A F) = p3gFiniteProjection o b (x::ρ) F (R (J A)) := by
  induction F with
  | nil => exact p3h_pair_realize_zero o b x ρ
  | cons i F ih =>
    change R (A₊ (p3kPairRow o b x ρ i A) (p3kPairRowSum o b x ρ A F)) = addH (S (E (e i) (R (J A))) (e i)) (p3gFiniteProjection o b (x::ρ) F (R (J A)))
    rw [p3h_pair_realize_add,p3k_row_realize,ih]

def p3kResponseJFinite (n : TreeN) (A : H) : H := p3kPairRowSum o b x ρ A (p3gPrefix (p3gTwice n))

theorem p3k_response_J_finite_eq (n : TreeN) (A : H) : p3kResponseJFinite o b x ρ n A = p3iPairJTruncated o b x ρ n A := by
  apply p3h_pair_realize_injective o b x ρ
  unfold p3kResponseJFinite p3iPairJTruncated
  rw [p3k_row_sum_realize,p3i_pair_mask_realizes_projection]

theorem p3k_response_J_strong (A : H) : OmegaHaarCompletionConverges o (fun n => R (p3kResponseJFinite o b x ρ n A)) (R (J A)) := by
  have h : (fun n => R (p3kResponseJFinite o b x ρ n A)) = fun n => R (p3iPairJTruncated o b x ρ n A) :=
    funext (fun n => congrArg R (p3k_response_J_finite_eq o b x ρ n A))
  rw [h]
  exact p3i_J_truncated_converges o b x ρ A

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3kPairRow
#print axioms LocalStar.Rootless.p3k_row_even
#print axioms LocalStar.Rootless.p3k_row_odd
#print axioms LocalStar.Rootless.p3k_row_realize
#print axioms LocalStar.Rootless.p3kPairRowSum
#print axioms LocalStar.Rootless.p3k_row_sum_realize
#print axioms LocalStar.Rootless.p3kResponseJFinite
#print axioms LocalStar.Rootless.p3k_response_J_finite_eq
#print axioms LocalStar.Rootless.p3k_response_J_strong
