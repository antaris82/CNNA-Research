import Phase3_0020.CofinalOptimality
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpaceLaws

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "ev" => p3gTwice
local notation "Q" => p3gFiniteProjection o b (x::ρ)
local notation "P" => p3gPrefix
local notation "t" => p3pTransfer o b x ρ
local notation "N" => p3hPairNeg o b x ρ

theorem p3t_inverse_contraction_isometry (T U : V → V) (ht : ∀ A, E (T A) (T A) ≤ E A A)
    (hu : ∀ A, E (U A) (U A) ≤ E A A) (h : ∀ A, U (T A) = A) (A : V) : E (T A) (T A) = E A A := by
  have h' := hu (T A)
  rw [h A] at h'
  exact TreeR.le_antisymm (ht A) h'

theorem p3t_skew_square_pair (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hq : ∀ A, T (T A) = N A) (A B : V) : E (T A) (T B) = E A B := by
  rw [hs A (T B),hq B]
  change -omegaHaarCompletion_pair o (R A) (R (N B)) = _
  rw [p3h_pair_realize_neg,omegaHaarCompletion_pair_neg_right,neg_neg]; rfl

theorem p3t_even_square_limit (A : V) : TreeR.ConvergesTo (fun n => p3gSquareSum (c A) (ev n)) (E A A) := by
  have h := p3g_strong_energy_converges o _ _ (p3h_pair_prefix_converges o b x ρ A)
  have he : (fun n => omegaHaarCompletion_energy o (Q (P (ev n)) (R A))) =
      fun n => p3gSquareSum (c A) (ev n) := by
    funext n
    exact p3f_unit_sum_energy o b x ρ _ (p3g_prefix_nodup (ev n)) _
  rw [he,← omegaHaarCompletion_pair_self] at h
  exact h

theorem p3t_pair_square_sum_eq (f g : TreeN → TreeR QStar)
    (h : ∀ n, f (TreeN.succ (ev n))*f (TreeN.succ (ev n)) + f (ev n)*f (ev n) =
      g (TreeN.succ (ev n))*g (TreeN.succ (ev n)) + g (ev n)*g (ev n)) (n : TreeN) :
    p3gSquareSum f (ev n) = p3gSquareSum g (ev n) := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    cases a
    change f (TreeN.succ (ev n))*f (TreeN.succ (ev n)) + (f (ev n)*f (ev n) + p3gSquareSum f (ev n)) =
      g (TreeN.succ (ev n))*g (TreeN.succ (ev n)) + (g (ev n)*g (ev n) + p3gSquareSum g (ev n))
    rw [← add_assoc (f (TreeN.succ (ev n))*f (TreeN.succ (ev n))),
      ← add_assoc (g (TreeN.succ (ev n))*g (TreeN.succ (ev n))),h n,ih]

theorem p3t_energy_of_pair_squares (A B : V)
    (h : ∀ n, c A (TreeN.succ (ev n))*c A (TreeN.succ (ev n)) + c A (ev n)*c A (ev n) =
      c B (TreeN.succ (ev n))*c B (TreeN.succ (ev n)) + c B (ev n)*c B (ev n)) : E A A = E B B := by
  have hA := p3t_even_square_limit o b x ρ A
  have hB := p3t_even_square_limit o b x ρ B
  have he : (fun n => p3gSquareSum (c A) (ev n)) = fun n => p3gSquareSum (c B) (ev n) :=
    funext (p3t_pair_square_sum_eq (c A) (c B) h)
  rw [he] at hA
  exact TreeR.limit_unique hA hB

theorem p3t_transfer_unit_square_action (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (i j : TreeN) (h : t T i j = 𝟙) (A : V) :
    c (T A) i*c (T A) i = c A j*c A j := by
  have he : c (T A) i = -E (T (u i)) A := by rw [p3m_coeff_pair,hs,neg_neg]
  rw [he,p3t_saturated_unit_column o b x ρ T hi i j h,p3m_pair_scale_left,← p3m_coeff_pair,neg_mul_neg,mul_mul_mul_comm]
  change t T i j*(c A j*c A j) = c A j*c A j
  rw [h,one_mul]

theorem p3t_cofinal_isometry (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (A : V) : E (T A) (T A) = E A A := by
  apply p3t_energy_of_pair_squares o b x ρ
  intro n
  have he := p3t_cofinal_partner_transfer o b x ρ T hs hi ho n
  have hf : t T (TreeN.succ (ev n)) (ev n) = 𝟙 := (p3p_transfer_symm o b x ρ T hs _ _).trans he
  rw [p3t_transfer_unit_square_action o b x ρ T hs hi _ _ hf A,
    p3t_transfer_unit_square_action o b x ρ T hs hi _ _ he A,add_comm]

theorem p3t_strong_isometry_limit (F : TreeN → V → V) (T : V → V)
    (hF : ∀ n A, E (F n A) (F n A) = E A A)
    (hT : ∀ A, OmegaHaarCompletionConverges o (fun n => R (F n A)) (R (T A))) (A : V) : E (T A) (T A) = E A A := by
  have h := p3g_strong_energy_converges o _ _ (hT A)
  have he : (fun n => omegaHaarCompletion_energy o (R (F n A))) = fun _ => E A A := by
    funext n
    rw [← omegaHaarCompletion_pair_self]
    exact hF n A
  rw [he,← omegaHaarCompletion_pair_self] at h
  exact TreeR.limit_unique h (omegaRealConverges_constant (E A A))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3t_inverse_contraction_isometry
#print axioms LocalStar.Rootless.p3t_skew_square_pair
#print axioms LocalStar.Rootless.p3t_even_square_limit
#print axioms LocalStar.Rootless.p3t_pair_square_sum_eq
#print axioms LocalStar.Rootless.p3t_energy_of_pair_squares
#print axioms LocalStar.Rootless.p3t_transfer_unit_square_action
#print axioms LocalStar.Rootless.p3t_cofinal_isometry
#print axioms LocalStar.Rootless.p3t_strong_isometry_limit
