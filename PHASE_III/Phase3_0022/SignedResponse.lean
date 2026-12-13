import Phase3_0022.SignActions
import Phase3_0012.Compression

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3v_sign_inj (s t : Bool) (h : p3iSign s = p3iSign t) : s = t := by
  have hn : (-𝟙 : TreeR QStar) ≠ 𝟙 := by
    intro he
    have hz : omegaRealTwo = 𝟘 := by
      unfold omegaRealTwo
      calc
        _ = (𝟙 : TreeR QStar) + -𝟙 := congrArg (fun z : TreeR QStar => 𝟙+z) he.symm
        _ = _ := add_neg_cancel _
    have hf := r165Half_two
    rw [hz,mul_zero] at hf
    exact TreeR.zero_ne_one hf
  cases s <;> cases t
  · rfl
  · exact False.elim (hn h)
  · exact False.elim (hn h.symm)
  · rfl

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "O" => p3hPairZero o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "F" => (fun n => p3gPrefix (ev n))

theorem p3v_signed_all_true (A : V) : T (fun _ => true) A = J A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T (fun _ => true) A) i = c (J A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3v_signed_coeff_even,p3i_pair_J_even]; change -(𝟙*c A (TreeN.succ (ev n))) = _; rw [one_mul]
  · rw [p3v_signed_coeff_odd,p3i_pair_J_odd]; change 𝟙*c A (ev n) = _; rw [one_mul]

theorem p3v_signed_all_false (A : V) : T (fun _ => false) A = A₋ (J A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T (fun _ => false) A) i = c (A₋ (J A)) i
  rw [p3i_coeff_neg]
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3v_signed_coeff_even,p3i_pair_J_even]; change -((-𝟙 : TreeR QStar)*c A (TreeN.succ (ev n))) = _; rw [neg_mul,one_mul]
  · rw [p3v_signed_coeff_odd,p3i_pair_J_odd]; change (-𝟙 : TreeR QStar)*c A (ev n) = _; rw [neg_mul,one_mul]

theorem p3v_signed_neg (σ : TreeN → Bool) (A : V) : T σ (A₋ A) = A₋ (T σ A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T σ (A₋ A)) i = c (A₋ (T σ A)) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · simp only [p3v_signed_coeff_even,p3i_coeff_neg,mul_neg]
  · simp only [p3v_signed_coeff_odd,p3i_coeff_neg,mul_neg]

private theorem p3v_zero_coeff (i : TreeN) : c O i = 𝟘 := by
  unfold p3iPairCoefficient
  rw [p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_right]

theorem p3v_signed_zero (σ : TreeN → Bool) : T σ O = O := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T σ O) i = c O i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · simp only [p3v_signed_coeff_even,p3v_zero_coeff,mul_zero,neg_zero]
  · simp only [p3v_signed_coeff_odd,p3v_zero_coeff,mul_zero]

private theorem p3v_difference_realizes (A B : V) : R (A₊ A (A₋ B)) = omegaHaarCompletion_difference o (R A) (R B) := by
  unfold omegaHaarCompletion_difference
  rw [p3h_pair_realize_add,p3h_pair_realize_neg]

theorem p3v_signed_distance (σ : TreeN → Bool) (A B : V) : δ (R (T σ A)) (R (T σ B)) = δ (R A) (R B) := by
  unfold r73HaarSqDist
  rw [← p3v_difference_realizes o b x ρ (T σ A) (T σ B),← p3v_signed_neg,← p3v_signed_add,
    ← p3v_difference_realizes o b x ρ A B,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  exact p3v_signed_pair o b x ρ σ _ _

def p3vSignedResponseExpr (σ : TreeN → Bool) (n : TreeN) : R181ResponseExpr := p3lCompressionExpr o b x ρ (T σ) (F n) (F n)

theorem p3v_signed_response_strong (σ : TreeN → Bool) (A : V) :
    OmegaHaarCompletionConverges o (fun n => r181ResponseEval o (p3vSignedResponseExpr o b x ρ σ n) (R A)) (R (T σ A)) := by
  unfold p3vSignedResponseExpr
  apply p3l_compression_strong o b x ρ (T σ) (p3v_signed_zero o b x ρ σ) (p3v_signed_add o b x ρ σ) (p3v_signed_scale o b x ρ σ) 𝟙
  intro B C
  rw [p3v_signed_distance,one_mul]
  exact TreeR.le_refl _

theorem p3v_signed_forward (σ : TreeN → Bool) (n : TreeN) : T σ (u (ev n)) = Aₛ (p3iSign (σ n)) (u (TreeN.succ (ev n))) := by
  have h := p3u_cofinal_forward o b x ρ (T σ) (p3v_signed_skew o b x ρ σ)
    (fun A => by rw [p3v_signed_pair]; exact TreeR.le_refl _) (p3v_signed_cofinal o b x ρ σ) n
  rw [p3v_signed_read] at h
  exact h

theorem p3v_signed_injective (σ τ : TreeN → Bool) (h : ∀ A, T σ A = T τ A) : σ = τ := by
  funext n
  apply p3v_sign_inj
  have he := congrArg (fun A : V => c A (TreeN.succ (ev n))) (h (u (ev n)))
  change p3uBlockSign o b x ρ (T σ) n = p3uBlockSign o b x ρ (T τ) n at he
  rw [p3v_signed_read,p3v_signed_read] at he
  exact he

theorem p3v_signed_reversal_gap (σ τ : TreeN → Bool) (n : TreeN) (h : σ n ≠ τ n) :
    δ (R (T σ (u (ev n)))) (R (T τ (u (ev n)))) = omegaRealTwo*omegaRealTwo := by
  let j := TreeN.succ (ev n)
  rw [p3v_signed_forward,p3v_signed_forward]
  unfold r73HaarSqDist
  rw [← p3v_difference_realizes o b x ρ]
  have he : A₋ (Aₛ (p3iSign (τ n)) (u j)) = Aₛ (-(p3iSign (τ n))) (u j) := by
    apply p3h_pair_coefficient_ext o b x ρ
    intro i
    change c (A₋ (Aₛ (p3iSign (τ n)) (u j))) i = c (Aₛ (-(p3iSign (τ n))) (u j)) i
    rw [p3i_coeff_neg,p3i_coeff_scale,p3i_coeff_scale,neg_mul]
  change omegaHaarCompletion_energy o (R (A₊ (Aₛ (p3iSign (σ n)) (u j)) (A₋ (Aₛ (p3iSign (τ n)) (u j))))) = _
  rw [he,← p3h_pair_scale_add_scalar,p3h_pair_realize_scale,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self]
  change ((p3iSign (σ n) + -(p3iSign (τ n)))*(p3iSign (σ n) + -(p3iSign (τ n)))) * E (u j) (u j) = _
  rw [p3i_pair_unit_energy,mul_one]
  generalize σ n = a at h ⊢
  generalize τ n = a' at h ⊢
  cases a <;> cases a'
  · exact False.elim (h rfl)
  · change ((-𝟙 : TreeR QStar) + -𝟙)*(-𝟙 + -𝟙) = omegaRealTwo*omegaRealTwo
    rw [← neg_add,neg_mul_neg] <;> rfl
  · change ((𝟙 : TreeR QStar) + -(-𝟙))*(𝟙 + -(-𝟙)) = omegaRealTwo*omegaRealTwo
    rw [neg_neg] <;> rfl
  · exact False.elim (h rfl)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3v_signed_all_true
#print axioms LocalStar.Rootless.p3v_signed_all_false
#print axioms LocalStar.Rootless.p3v_signed_neg
#print axioms LocalStar.Rootless.p3v_signed_zero
#print axioms LocalStar.Rootless.p3v_signed_distance
#print axioms LocalStar.Rootless.p3vSignedResponseExpr
#print axioms LocalStar.Rootless.p3v_signed_response_strong
#print axioms LocalStar.Rootless.p3v_signed_forward
#print axioms LocalStar.Rootless.p3v_signed_injective
#print axioms LocalStar.Rootless.p3v_signed_reversal_gap
