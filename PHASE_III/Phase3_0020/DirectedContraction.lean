import Phase3_0016.DirectedRigidity
import Phase3_0016.TransferBounds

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
local notation "J" => p3hPairJ o b x ρ
local notation "ev" => p3gTwice
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "t" => p3pTransfer o b x ρ

theorem p3t_unit_transfer_forces_column (T : V → V) (hi : ∀ A, E (T A) (T A) ≤ E A A)
    (i k j : TreeN) (hk : t T i k = 𝟙) (hj : j ≠ k) : c (T (u i)) j = 𝟘 := by
  have hn : NodupL [j,k] := ⟨fun h => by
    rcases h with h | h
    · exact hj h
    · exact h.elim,⟨fun h => h.elim,True.intro⟩⟩
  have h := p3p_transfer_column_bound o b x ρ T hi [j,k] hn i
  change t T i j + (t T i k + 𝟘) ≤ 𝟙 at h
  rw [hk,add_zero] at h
  have h' := TreeR.add_le_add_right (-𝟙) h
  rw [add_assoc,add_neg_cancel,add_zero] at h'
  exact (omegaReal_square_eq_zero_iff _).1 (TreeR.le_antisymm h' (p3p_transfer_nonneg o b x ρ T i j))

theorem p3t_saturated_unit_column (T : V → V) (hi : ∀ A, E (T A) (T A) ≤ E A A)
    (i k : TreeN) (hk : t T i k = 𝟙) : T (u i) = Aₛ (c (T (u i)) k) (u k) :=
  p3n_single_column o b x ρ _ k (fun j hj => p3t_unit_transfer_forces_column o b x ρ T hi i k j hk hj)

def p3tDirectedRead (T : V → V) : Prop :=
  ∀ n, c (T (u (ev n))) (TreeN.succ (ev n)) = 𝟙

theorem p3t_directed_read_of_response (T : V → V) (hd : p3pDirectedCompatible o b x ρ T) : p3tDirectedRead o b x ρ T := by
  intro n
  rw [p3p_directed_forward o b x ρ T hd,p3k_unit_coefficient_self]

theorem p3t_directed_response_of_read (T : V → V) (hi : ∀ A, E (T A) (T A) ≤ E A A)
    (hd : p3tDirectedRead o b x ρ T) : p3pDirectedCompatible o b x ρ T := by
  intro n
  have h : t T (ev n) (TreeN.succ (ev n)) = 𝟙 := by
    unfold p3pTransfer
    rw [hd n,one_mul]
  rw [p3t_saturated_unit_column o b x ρ T hi _ _ h,hd n,p3h_pair_scale_one,
    p3o_directed_even_J,p3i_pair_unit_J_odd]

theorem p3t_directed_contraction_reverse (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (hd : p3tDirectedRead o b x ρ T) (n : TreeN) :
    T (u (TreeN.succ (ev n))) = A₋ (u (ev n)) := by
  have hc : c (T (u (TreeN.succ (ev n)))) (ev n) = -𝟙 := by
    rw [p3n_skew_coeff o b x ρ T hs,hd n]
  have ht : t T (TreeN.succ (ev n)) (ev n) = 𝟙 := by
    unfold p3pTransfer
    rw [hc,neg_mul_neg,one_mul]
  rw [p3t_saturated_unit_column o b x ρ T hi _ _ ht,hc,← p3m_scale_neg_vector,p3h_pair_scale_one]

theorem p3t_directed_contraction_unique (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (hd : p3tDirectedRead o b x ρ T) (A : V) : T A = J A := by
  apply p3p_skew_unit_ext o b x ρ T J hs (p3h_pair_J_skew o b x ρ) _ A
  intro i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3p_directed_forward o b x ρ T (p3t_directed_response_of_read o b x ρ T hi hd),p3i_pair_unit_J_odd]
  · rw [p3t_directed_contraction_reverse o b x ρ T hs hi hd,p3m_unit_J_reverse]

theorem p3t_directed_contraction_isometry (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (hd : p3tDirectedRead o b x ρ T) (A B : V) : E (T A) (T B) = E A B := by
  rw [p3t_directed_contraction_unique o b x ρ T hs hi hd A,p3t_directed_contraction_unique o b x ρ T hs hi hd B,p3h_pair_J_isometry]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3t_unit_transfer_forces_column
#print axioms LocalStar.Rootless.p3t_saturated_unit_column
#print axioms LocalStar.Rootless.p3tDirectedRead
#print axioms LocalStar.Rootless.p3t_directed_read_of_response
#print axioms LocalStar.Rootless.p3t_directed_response_of_read
#print axioms LocalStar.Rootless.p3t_directed_contraction_reverse
#print axioms LocalStar.Rootless.p3t_directed_contraction_unique
#print axioms LocalStar.Rootless.p3t_directed_contraction_isometry
