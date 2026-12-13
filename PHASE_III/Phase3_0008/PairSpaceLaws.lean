import Phase3_0008.PairSpace
import Rootless_Global.G598HaarHalfAnglePlane

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3hZeroStreams : P3gStreams := ⟨fun _ => constSeq 𝟘,fun _ => constSeq 𝟘⟩

theorem p3h_zero_coeff (i : TreeN) : p3gStreamCoeff p3hZeroStreams i = 𝟘 := by
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 <;> rfl

theorem p3h_zero_square (n : TreeN) : p3gSquareSum (p3gStreamCoeff p3hZeroStreams) n = 𝟘 := by
  unfold p3gSquareSum
  apply SComplex.sumRL_eq_zero
  intro i hi
  rw [p3h_zero_coeff,zero_mul]

def p3hBlockZero : P3gBlockData := ⟨p3hZeroStreams,fun _ => TreeN.zero,by
  intro k n m hn hm
  rw [p3h_zero_square,p3h_zero_square,neg_zero,add_zero,← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg k)⟩

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "K" => p3hPairK o b x ρ

theorem p3h_zero_partial (n : TreeN) : p3gBlockPartial o b (x::ρ) p3hBlockZero n = omegaHaarCompletion_zero o := by
  apply omegaHaarCompletion_pair_ext o
  intro Z
  unfold p3gBlockPartial p3gPartial
  rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_zero_right]
  apply SComplex.sumRL_eq_zero
  intro i hi
  change p3gStreamCoeff p3hZeroStreams i * _ = 𝟘
  rw [p3h_zero_coeff,zero_mul]

theorem p3h_block_zero_limit : p3gBlockLimit o b x ρ p3hBlockZero = omegaHaarCompletion_zero o :=
  omegaHaarCompletion_limit_unique o _ _ _ (p3g_block_limit_converges o b x ρ p3hBlockZero)
    (p3c_eventual_constant_converges o _ _ TreeN.zero (fun n _ => p3h_zero_partial o b x ρ n))

def p3hPairZero : H := p3hPairClass o b x ρ p3hBlockZero

theorem p3h_pair_realize_zero : R (p3hPairZero o b x ρ) = omegaHaarCompletion_zero o := p3h_block_zero_limit o b x ρ

theorem p3h_pair_add_assoc (A B C : H) : A₊ (A₊ A B) C = A₊ A (A₊ B C) := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_add,p3h_pair_realize_add,p3h_pair_realize_add,p3h_pair_realize_add,omegaHaarCompletion_add_assoc]

theorem p3h_pair_add_comm (A B : H) : A₊ A B = A₊ B A := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_add,p3h_pair_realize_add,omegaHaarCompletion_add_comm]

theorem p3h_pair_add_zero (A : H) : A₊ A (p3hPairZero o b x ρ) = A := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_add,p3h_pair_realize_zero,omegaHaarCompletion_add_zero]

theorem p3h_pair_add_neg_cancel (A : H) : A₊ A (A₋ A) = p3hPairZero o b x ρ := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_add,p3h_pair_realize_neg,p3h_pair_realize_zero,omegaHaarCompletion_add_neg_cancel]

theorem p3h_pair_scale_one (A : H) : Aₛ 𝟙 A = A := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_scale,omegaHaarCompletion_scale_one]

theorem p3h_pair_scale_mul (r s : TreeR QStar) (A : H) : Aₛ r (Aₛ s A) = Aₛ (r*s) A := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_scale,p3h_pair_realize_scale,p3h_pair_realize_scale,omegaHaarCompletion_scale_mul]

theorem p3h_pair_scale_add (r : TreeR QStar) (A B : H) : Aₛ r (A₊ A B) = A₊ (Aₛ r A) (Aₛ r B) := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_scale,p3h_pair_realize_add,p3h_pair_realize_add,p3h_pair_realize_scale,p3h_pair_realize_scale,omegaHaarCompletion_scale_add]

theorem p3h_pair_scale_add_scalar (r s : TreeR QStar) (A : H) : Aₛ (r+s) A = A₊ (Aₛ r A) (Aₛ s A) := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3h_pair_realize_scale,p3h_pair_realize_add,p3h_pair_realize_scale,p3h_pair_realize_scale,omegaHaarCompletion_scale_add_scalar]

theorem p3h_pair_E_add_right (A B C : H) : E A (A₊ B C) = E A B + E A C := by
  unfold p3hPairE
  rw [p3h_pair_realize_add,omegaHaarCompletion_pair_add_right]

theorem p3h_pair_E_scale_right (A B : H) (r : TreeR QStar) : E A (Aₛ r B) = r * E A B := by
  unfold p3hPairE
  rw [p3h_pair_realize_scale,omegaHaarCompletion_pair_scale_right]

theorem p3h_pair_E_nonneg (A : H) : 𝟘 ≤ E A A := omegaHaarCompletion_pair_nonneg o _

theorem p3h_pair_E_definite (A : H) : E A A = 𝟘 ↔ A = p3hPairZero o b x ρ := by
  constructor
  · intro h
    apply p3h_pair_realize_injective o b x ρ
    rw [p3h_pair_realize_zero]
    exact (omegaHaarCompletion_pair_definite o _).1 h
  · intro h
    unfold p3hPairE
    rw [h,p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_right]

theorem p3h_hermitian_K_conjugate (A B : H) : p3hHermitian o b x ρ (K A) (K B) = r173RotationInv (p3hHermitian o b x ρ A B) := by
  unfold p3hHermitian r173RotationInv
  apply Prod.ext
  · exact p3h_pair_K_isometry o b x ρ A B
  · change E (J (K A)) (K B) = -E (J A) B
    rw [p3h_pair_JK_anticommute]
    unfold p3hPairE
    rw [p3h_pair_realize_neg,omegaHaarCompletion_pair_comm o (omegaHaarCompletion_neg o _) _,omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_comm o (p3hPairRealize o b x ρ (K B)) _]
    exact congrArg (fun z : TreeR QStar => -z) (p3h_pair_K_isometry o b x ρ (J A) B)

theorem p3h_realized_residual_orthogonal (A : H) : omegaHaarCompletion_pair o
    (omegaHaarCompletion_difference o (r249Eta o b (x::ρ)) (p3cArityLimit o b (x::ρ))) (R A) = 𝟘 := by
  induction A using Quotient.ind with
  | _ D => exact p3g_ancestor_residual_pair_series o b (x::ρ) (fun n => p3gPrefix (p3gTwice n))
              (fun _ => p3gStreamCoeff D.streams) _ (p3g_block_limit_converges o b x ρ D)

theorem p3h_ancestor_not_realized_of_pair_ne (h : omegaHaarCompletion_pair o
    (omegaHaarCompletion_difference o (r249Eta o b (x::ρ)) (p3cArityLimit o b (x::ρ))) (r249Eta o b (x::ρ)) ≠ 𝟘) :
    ¬ p3hRealized o b x ρ (r249Eta o b (x::ρ)) := by
  intro hr
  obtain ⟨A,hA⟩ := (p3h_pair_realize_image o b x ρ _).2 hr
  exact h (hA ▸ p3h_realized_residual_orthogonal o b x ρ A)

def p3hPairComplexScale (c : r173RotationCoord) (A : H) : H := A₊ (Aₛ c.1 A) (Aₛ c.2 (J A))

theorem p3h_hermitian_complex_right (c : r173RotationCoord) (A B : H) :
    p3hHermitian o b x ρ A (p3hPairComplexScale o b x ρ c B) =
      r173RotationMul c (p3hHermitian o b x ρ A B) := by
  unfold p3hHermitian p3hPairComplexScale r173RotationMul
  apply Prod.ext
  · change E A (A₊ (Aₛ c.1 B) (Aₛ c.2 (J B))) = c.1 * E A B + -(c.2 * E (J A) B)
    rw [p3h_pair_E_add_right,p3h_pair_E_scale_right,p3h_pair_E_scale_right,p3h_pair_J_skew,mul_neg,neg_neg]
  · change E (J A) (A₊ (Aₛ c.1 B) (Aₛ c.2 (J B))) = c.2 * E A B + c.1 * E (J A) B
    rw [p3h_pair_E_add_right,p3h_pair_E_scale_right,p3h_pair_E_scale_right,p3h_pair_J_isometry,add_comm]


theorem p3h_pair_J_diagonal_zero (A : H) : E (J A) A = 𝟘 := by
  have h := p3h_pair_J_skew o b x ρ A A
  have hc : E A (J A) = E (J A) A := omegaHaarCompletion_pair_comm o _ _
  rw [hc] at h
  have hz : omegaRealTwo * E (J A) A = 𝟘 := by
    rw [omegaRealTwo_mul_eq_add]
    calc
      E (J A) A + E (J A) A = E (J A) A + -E (J A) A := congrArg (fun z => E (J A) A + z) h
      _ = 𝟘 := add_neg_cancel _
  have ht : omegaRealTwo ≠ 𝟘 := by
    intro hz'
    have h1 := r165Two_half
    rw [hz',zero_mul] at h1
    exact TreeR.zero_ne_one h1
  exact TreeR.eq_zero_of_mul_eq_zero_of_ne ht hz

theorem p3h_hermitian_diagonal (A : H) : p3hHermitian o b x ρ A A = (E A A,𝟘) := by
  unfold p3hHermitian
  rw [p3h_pair_J_diagonal_zero]

theorem p3h_block_projection_partial (D : P3gBlockData) (n : TreeN) :
    p3gFiniteProjection o b (x::ρ) (p3gPrefix (p3gTwice n)) (p3gBlockLimit o b x ρ D) =
      p3gBlockPartial o b (x::ρ) D n := by
  unfold p3gFiniteProjection p3gBlockPartial p3gPartial
  rw [show (fun i => omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) (p3gBlockLimit o b x ρ D)) =
      p3gStreamCoeff D.streams from funext (p3g_block_limit_coefficient o b x ρ D)]

theorem p3h_pair_prefix_converges (A : H) : OmegaHaarCompletionConverges o
    (fun n => p3gFiniteProjection o b (x::ρ) (p3gPrefix (p3gTwice n)) (R A)) (R A) := by
  induction A using Quotient.ind with
  | _ D =>
    change OmegaHaarCompletionConverges o (fun n => p3gFiniteProjection o b (x::ρ) (p3gPrefix (p3gTwice n)) (p3gBlockLimit o b x ρ D)) (p3gBlockLimit o b x ρ D)
    have he : (fun n => p3gFiniteProjection o b (x::ρ) (p3gPrefix (p3gTwice n)) (p3gBlockLimit o b x ρ D)) =
      p3gBlockPartial o b (x::ρ) D := funext (p3h_block_projection_partial o b x ρ D)
    rw [he]
    exact p3g_block_limit_converges o b x ρ D

theorem p3h_pair_coefficient_ext (A B : H) (h : ∀ i, omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) (R A) =
    omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) (R B)) : A = B := by
  apply p3h_pair_realize_injective o b x ρ
  induction A using Quotient.ind with
  | _ D =>
    induction B using Quotient.ind with
    | _ F =>
      apply p3g_block_limit_congr o b x ρ
      intro i
      have hi := h i
      change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) (p3gBlockLimit o b x ρ D) =
        omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) (p3gBlockLimit o b x ρ F) at hi
      rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient] at hi
      exact hi

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3hZeroStreams
#print axioms LocalStar.Rootless.p3h_zero_coeff
#print axioms LocalStar.Rootless.p3h_zero_square
#print axioms LocalStar.Rootless.p3hBlockZero
#print axioms LocalStar.Rootless.p3h_zero_partial
#print axioms LocalStar.Rootless.p3h_block_zero_limit
#print axioms LocalStar.Rootless.p3hPairZero
#print axioms LocalStar.Rootless.p3h_pair_realize_zero
#print axioms LocalStar.Rootless.p3h_pair_add_assoc
#print axioms LocalStar.Rootless.p3h_pair_add_comm
#print axioms LocalStar.Rootless.p3h_pair_add_zero
#print axioms LocalStar.Rootless.p3h_pair_add_neg_cancel
#print axioms LocalStar.Rootless.p3h_pair_scale_one
#print axioms LocalStar.Rootless.p3h_pair_scale_mul
#print axioms LocalStar.Rootless.p3h_pair_scale_add
#print axioms LocalStar.Rootless.p3h_pair_scale_add_scalar
#print axioms LocalStar.Rootless.p3h_pair_E_add_right
#print axioms LocalStar.Rootless.p3h_pair_E_scale_right
#print axioms LocalStar.Rootless.p3h_pair_E_nonneg
#print axioms LocalStar.Rootless.p3h_pair_E_definite
#print axioms LocalStar.Rootless.p3h_hermitian_K_conjugate
#print axioms LocalStar.Rootless.p3h_realized_residual_orthogonal
#print axioms LocalStar.Rootless.p3h_ancestor_not_realized_of_pair_ne
#print axioms LocalStar.Rootless.p3hPairComplexScale
#print axioms LocalStar.Rootless.p3h_hermitian_complex_right
#print axioms LocalStar.Rootless.p3h_pair_J_diagonal_zero
#print axioms LocalStar.Rootless.p3h_hermitian_diagonal
#print axioms LocalStar.Rootless.p3h_block_projection_partial
#print axioms LocalStar.Rootless.p3h_pair_prefix_converges
#print axioms LocalStar.Rootless.p3h_pair_coefficient_ext
