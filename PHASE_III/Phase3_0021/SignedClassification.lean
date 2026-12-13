import Phase3_0020.EnergyRigidity
import Phase3_0013.OrderedPair

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "ev" => p3gTwice
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "t" => p3pTransfer o b x ρ

def p3uBlockSign (T : V → V) (n : TreeN) : TreeR QStar := c (T (u (ev n))) (TreeN.succ (ev n))

theorem p3u_cofinal_sign_square (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (n : TreeN) :
    p3uBlockSign o b x ρ T n * p3uBlockSign o b x ρ T n = 𝟙 :=
  p3t_cofinal_partner_transfer o b x ρ T hs hi ho n

theorem p3u_cofinal_forward (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (n : TreeN) :
    T (u (ev n)) = Aₛ (p3uBlockSign o b x ρ T n) (u (TreeN.succ (ev n))) :=
  p3t_saturated_unit_column o b x ρ T hi _ _ (p3t_cofinal_partner_transfer o b x ρ T hs hi ho n)

theorem p3u_cofinal_reverse (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (n : TreeN) :
    T (u (TreeN.succ (ev n))) = Aₛ (-(p3uBlockSign o b x ρ T n)) (u (ev n)) := by
  have ht := (p3p_transfer_symm o b x ρ T hs (TreeN.succ (ev n)) (ev n)).trans
    (p3t_cofinal_partner_transfer o b x ρ T hs hi ho n)
  have he := p3t_saturated_unit_column o b x ρ T hi _ _ ht
  rw [p3n_skew_coeff o b x ρ T hs] at he
  exact he

theorem p3u_cofinal_coeff_even (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (A : V) (n : TreeN) :
    c (T A) (ev n) = -(p3uBlockSign o b x ρ T n * c A (TreeN.succ (ev n))) := by
  have he : c (T A) (ev n) = -E (T (u (ev n))) A := by rw [p3m_coeff_pair,hs,neg_neg]
  rw [he,p3u_cofinal_forward o b x ρ T hs hi ho,p3m_pair_scale_left,← p3m_coeff_pair]

theorem p3u_cofinal_coeff_odd (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (A : V) (n : TreeN) :
    c (T A) (TreeN.succ (ev n)) = p3uBlockSign o b x ρ T n * c A (ev n) := by
  have he : c (T A) (TreeN.succ (ev n)) = -E (T (u (TreeN.succ (ev n)))) A := by rw [p3m_coeff_pair,hs,neg_neg]
  rw [he,p3u_cofinal_reverse o b x ρ T hs hi ho,p3m_pair_scale_left,← p3m_coeff_pair,neg_mul,neg_neg]

theorem p3u_cofinal_square (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (A : V) : T (T A) = A₋ A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T (T A)) i = c (A₋ A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3u_cofinal_coeff_even o b x ρ T hs hi ho,p3u_cofinal_coeff_odd o b x ρ T hs hi ho,
      ← mul_assoc,p3u_cofinal_sign_square o b x ρ T hs hi ho,one_mul,p3i_coeff_neg]
  · rw [p3u_cofinal_coeff_odd o b x ρ T hs hi ho,p3u_cofinal_coeff_even o b x ρ T hs hi ho,
      mul_neg,← mul_assoc,p3u_cofinal_sign_square o b x ρ T hs hi ho,one_mul,p3i_coeff_neg]

theorem p3u_cofinal_pair_isometry (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (A B : V) : E (T A) (T B) = E A B :=
  p3t_skew_square_pair o b x ρ T hs (p3u_cofinal_square o b x ρ T hs hi ho) A B

theorem p3u_consecutive_unit_conflict (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (i : TreeN)
    (h₁ : c (T (u i)) (TreeN.succ i) = 𝟙) (h₂ : c (T (u (TreeN.succ i))) (TreeN.succ (TreeN.succ i)) = 𝟙) : False := by
  have ht : t T (TreeN.succ i) (TreeN.succ (TreeN.succ i)) = 𝟙 := by
    unfold p3pTransfer
    rw [h₂,one_mul]
  have hn : i ≠ TreeN.succ (TreeN.succ i) := TreeN.ne_of_lt (TreeN.lt_trans (TreeN.lt_succ_self i) (TreeN.lt_succ_self (TreeN.succ i)))
  have hz := p3t_unit_transfer_forces_column o b x ρ T hi (TreeN.succ i) (TreeN.succ (TreeN.succ i)) i ht hn
  rw [p3n_skew_coeff o b x ρ T hs,h₁] at hz
  have he := congrArg (fun z : TreeR QStar => -z) hz
  rw [neg_neg,neg_zero] at he
  exact TreeR.zero_ne_one he.symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3uBlockSign
#print axioms LocalStar.Rootless.p3u_cofinal_sign_square
#print axioms LocalStar.Rootless.p3u_cofinal_forward
#print axioms LocalStar.Rootless.p3u_cofinal_reverse
#print axioms LocalStar.Rootless.p3u_cofinal_coeff_even
#print axioms LocalStar.Rootless.p3u_cofinal_coeff_odd
#print axioms LocalStar.Rootless.p3u_cofinal_square
#print axioms LocalStar.Rootless.p3u_cofinal_pair_isometry

#print axioms LocalStar.Rootless.p3u_consecutive_unit_conflict
