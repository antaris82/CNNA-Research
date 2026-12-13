import Phase3_0051.ProjectionRealization
import Phase3_0019.TransferTail

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3bb_reciprocal_modulus (C : QStar) (k d : TreeN)
    (h : TreeN.PathLE (TOField.archBound (C * inv (eps (K := QStar) k))) d) :
    C * inv (r249M d) ≤ eps (K := QStar) k := by
  let e := eps (K := QStar) k
  have he : (𝟘 : QStar) < e := eps_pos k
  have hd : (𝟘 : QStar) < r249M d := TOField.natCast_pos (TreeN.zero_lt_succ d)
  have h0 : C * inv e ≤ r249M d := by
    apply TOField.le_trans (TOField.le_archBound (C * inv e))
    apply TOField.natCast_le
    exact TreeN.le_trans h (TreeN.le_of_lt (TreeN.lt_succ_self d))
  have h1 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt he) h0
  rw [mul_assoc C (inv e) e,inv_mul_cancel' (LocalStar.ne_zero_of_pos he),mul_one] at h1
  have h2 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hd)) h1
  rw [mul_comm (r249M d) e,mul_assoc e (r249M d) (inv (r249M d)),
    mul_inv_cancel' (LocalStar.ne_zero_of_pos hd),mul_one] at h2
  exact h2

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "B" => (fun i => TreeR.ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+i)))
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))

include o in
theorem p3bb_weighted_square_bound (c : TreeN → TreeR QStar) (K : QStar) (hK : 𝟘 ≤ K) (N n m : TreeN)
    (hc : ∀ i, TreeN.PathLE N i → c i*c i ≤ TreeR.ofQ K * d i)
    (hn : TreeN.PathLE N n) (hm : TreeN.PathLE n m) :
    p3gSquareSum c m + -p3gSquareSum c n ≤ TreeR.ofQ K * B n := by
  have step (i : TreeN) (hi : TreeN.PathLE N i) :
      p3gSquareSum c (TreeN.succ i) + TreeR.ofQ K * B (TreeN.succ i) ≤ p3gSquareSum c i + TreeR.ofQ K * B i := by
    have he : d i + B (TreeN.succ i) = B i := by
      dsimp only
      rw [p3s_weight_tail_step o b x ρ i,add_assoc,neg_add_cancel,add_zero]
    have hh := TreeR.add_le_add_right (TreeR.ofQ K * B (TreeN.succ i)) (hc i hi)
    rw [← left_distrib,he] at hh
    change (c i*c i + p3gSquareSum c i) + TreeR.ofQ K * B (TreeN.succ i) ≤ _
    rw [add_comm (c i*c i),add_assoc]
    exact TreeR.add_le_add_left _ hh
  obtain ⟨j,rfl⟩ := TreeN.exists_of_le hm
  have hacc : ∀ j : TreeN, p3gSquareSum c (n+j) + TreeR.ofQ K * B (n+j) ≤ p3gSquareSum c n + TreeR.ofQ K * B n := by
    intro j
    induction j with
    | nil => rw [show ([] : TreeN) = TreeN.zero from rfl,TreeN.add_zero]; exact TreeR.le_refl _
    | cons u j ih =>
      cases u
      change p3gSquareSum c (n+TreeN.succ j) + TreeR.ofQ K * B (n+TreeN.succ j) ≤ _
      rw [TreeN.add_succ]
      exact TreeR.le_trans (step (n+j) (TreeN.le_trans hn (TreeN.le_add n j))) ih
  have hk : (𝟘 : TreeR QStar) ≤ TreeR.ofQ K := by
    rw [← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ hK
  have hz := TreeR.mul_le_mul_of_nonneg_left hk (p3s_tail_nonneg o b x ρ (n+j))
  rw [mul_zero] at hz
  have h1 := TreeR.add_le_add_left (p3gSquareSum c (n+j)) hz
  rw [add_zero] at h1
  have h2 := TreeR.add_le_add_right (-p3gSquareSum c n) (TreeR.le_trans h1 (hacc j))
  rw [add_right_comm,add_neg_cancel,zero_add] at h2
  exact h2

include o in
theorem p3bb_weighted_square_modulus (c : TreeN → TreeR QStar) (K : QStar) (hK : 𝟘 ≤ K) (N : TreeN)
    (hc : ∀ i, TreeN.PathLE N i → c i*c i ≤ TreeR.ofQ K * d i) :
    p3gSquareTail c (fun k => TreeN.maxN N (TOField.archBound ((K*(p3bArityCoefficient b (Word.depth (x::ρ))*r249NormSq b (Word.depth (x::ρ)))) * inv (eps (K := QStar) k)))) := by
  intro k n m hn hm
  apply TreeR.le_trans (p3bb_weighted_square_bound o b x ρ c K hK N n m hc (TreeN.le_of_maxN_le_left hn) hm)
  dsimp only
  rw [← TreeR.ofQ_mul]
  apply TreeR.ofQ_le_ofQ
  unfold p3cTailQ
  rw [← mul_assoc]
  apply p3bb_reciprocal_modulus
  apply TreeN.le_trans (TreeN.le_of_maxN_le_right hn)
  rw [TreeN.add_comm b n]
  exact TreeN.le_add n b

theorem p3bb_projection_of_weight_bound (X : R174Vector o) (K : QStar) (hK : 𝟘 ≤ K) (N : TreeN)
    (hc : ∀ i, TreeN.PathLE N i →
      omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) X *
      omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) X ≤ TreeR.ofQ K * d i) :
    ∃ A : P3hPairSpace o b x ρ, ∀ i,
      omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) (p3hPairRealize o b x ρ A) =
      omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) X := by
  apply p3ba_projection_coefficients o b x ρ X _
  exact p3bb_weighted_square_modulus o b x ρ _ K hK N hc

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bb_reciprocal_modulus
#print axioms LocalStar.Rootless.p3bb_weighted_square_bound
#print axioms LocalStar.Rootless.p3bb_weighted_square_modulus

#print axioms LocalStar.Rootless.p3bb_projection_of_weight_bound
