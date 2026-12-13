import Phase3_0018.ApproximateKernel

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
local notation "S" => SComplex.sumRL
local notation "P" => p3gPrefix

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "A" => p3qActualMatrix o b x ρ
local notation "H" => p3pRectangle o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ

theorem p3r_transfer_matrix (T : V → V) (i j : TreeN) :
    p3pTransfer o b x ρ T i j = A T j i*A T j i := rfl

theorem p3r_frobenius_rectangle (T : V → V) (I : List TreeN) :
    p3rFrobeniusSquare I (A T) = H T I I := by
  unfold p3rFrobeniusSquare p3qVectorSquare p3pRectangle
  rw [SComplex.sumRL_swap (fun i j => A T i j*A T i j) I I] <;> rfl

theorem p3r_actual_odd_approx (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y)) (n k : TreeN) :
    ∃ B : TreeN → TreeN → QStar,
      p3qRationalKernel (P (TreeN.succ (p3gTwice n))) B ∧
      ∀ i j, InL i (P (TreeN.succ (p3gTwice n))) → InL j (P (TreeN.succ (p3gTwice n))) →
        TreeR.RClose (A T i j) (TreeR.ofQ (B i j)) (eps k) := by
  obtain ⟨B,hsk,hz,hclose⟩ := p3q_skew_matrix_rat_approx (P (TreeN.succ (p3gTwice n))) (A T) k
    (fun i j => p3n_skew_coeff o b x ρ T hs j i) (fun i => p3n_skew_diagonal o b x ρ T hs i)
  exact ⟨B,p3q_odd_prefix_rational_kernel n B hsk hz,hclose⟩

theorem p3r_odd_bound (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) : p3qOddBound o b x ρ T := by
  intro n
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let I := P (TreeN.succ (p3gTwice n))
  let r := S (P (p3gTwice n)) (fun _ => (𝟙 : TreeR QStar))
  obtain ⟨l,hl⟩ := p3r_precision I k
  obtain ⟨B,hB,hclose⟩ := p3r_actual_odd_approx o b x ρ T hs n l
  obtain ⟨v,hv,he⟩ := p3r_approx_kernel_bound I (A T) B (eps l) hB hclose
  have hI : NodupL I := p3g_prefix_nodup _
  have hc := p3q_matrix_contraction o b x ρ T hs hi I hI
  have h := p3r_frobenius_approx_bound I hI (A T) hc v hv (TreeR.ofQ (eps k)) (TreeR.le_trans he hl)
  rw [p3r_frobenius_rectangle] at h
  have hcount : S I (fun _ => (𝟙 : TreeR QStar)) = 𝟙+r := rfl
  rw [hcount] at h
  have h' := TreeR.add_le_add_right (-(𝟙 : TreeR QStar)) h
  rw [add_assoc (H T I I) 𝟙,add_neg_cancel,add_zero] at h'
  have h'' : (𝟙+r)+TreeR.ofQ (eps k)+ -(𝟙 : TreeR QStar) = r+TreeR.ofQ (eps k) := by
    rw [add_comm 𝟙 r,add_assoc r 𝟙,add_comm 𝟙 (TreeR.ofQ (eps k)),← add_assoc r,add_assoc (r+TreeR.ofQ (eps k)),add_neg_cancel,add_zero]
  rw [h''] at h'
  exact h'

theorem p3r_score_optimal (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (m : TreeN) :
    p3oPairWeightedScore o b x ρ (P m) T ≤ p3oPairWeightedScore o b x ρ (P m) J :=
  p3q_score_optimal_of_odd o b x ρ T hs hi (p3r_odd_bound o b x ρ T hs hi) m

theorem p3r_score_equal_even_cut (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (m n : TreeN)
    (he : p3oPairWeightedScore o b x ρ (P m) T = p3oPairWeightedScore o b x ρ (P m) J)
    (hcut : TreeN.PathLE (p3gTwice (TreeN.succ n)) m) : p3oCutCompatible o b x ρ T (p3gTwice (TreeN.succ n)) :=
  p3q_score_equal_even_cut o b x ρ T hs hi (p3r_odd_bound o b x ρ T hs hi) m n he hcut

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3r_transfer_matrix
#print axioms LocalStar.Rootless.p3r_frobenius_rectangle
#print axioms LocalStar.Rootless.p3r_actual_odd_approx
#print axioms LocalStar.Rootless.p3r_odd_bound
#print axioms LocalStar.Rootless.p3r_score_optimal
#print axioms LocalStar.Rootless.p3r_score_equal_even_cut
