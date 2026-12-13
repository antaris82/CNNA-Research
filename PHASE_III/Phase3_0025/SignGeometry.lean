import Phase3_0024.SignCompleteness
import Phase3_0010.MaskGeometry
import Phase3_0022.SignedResponse

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3y_sign_sub (s t : Bool) (a : TreeR QStar) :
    p3iSign s*a + -(p3iSign t*a) = omegaRealTwo*(p3iSign s*(if !(s == t) then a else 𝟘)) := by
  cases s <;> cases t <;> simp only [p3iSign, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.not_false, one_mul, neg_mul, neg_neg, mul_zero, add_neg_cancel, neg_add_cancel, omegaRealTwo_mul_eq_add]

private theorem p3y_sign_sub_even (s t : Bool) (a : TreeR QStar) :
    -(p3iSign s*a) + -(-(p3iSign t*a)) = omegaRealTwo*(-(p3iSign s*(if !(s == t) then a else 𝟘))) := by
  rw [← neg_add, p3y_sign_sub, mul_neg]

def p3yDifferenceMask (σ τ : TreeN → Bool) (i : TreeN) : Bool :=
  !(σ (p3gPairAddress i).1 == τ (p3gPairAddress i).1)

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice
local notation "T" => p3vSignedJ o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "C" => (fun r => p3iCutMask (ev r))
local notation "P" => (fun r => M (C r))

theorem p3y_signed_difference (σ τ : TreeN → Bool) (A : V) :
    A₊ (T σ A) (A₋ (T τ A)) = Aₛ omegaRealTwo (T σ (M (p3yDifferenceMask σ τ) A)) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (A₊ (T σ A) (A₋ (T τ A))) i = c (Aₛ omegaRealTwo (T σ (M (p3yDifferenceMask σ τ) A))) i
  rw [p3i_coeff_add,p3i_coeff_neg,p3i_coeff_scale]
  rcases p3i_index_cases i with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [p3v_signed_coeff_even,p3v_signed_coeff_even,p3v_signed_coeff_even,p3i_pair_mask_coeff]
    unfold p3yDifferenceMask
    rw [p3g_address_odd]
    exact p3y_sign_sub_even _ _ _
  · rw [p3v_signed_coeff_odd,p3v_signed_coeff_odd,p3v_signed_coeff_odd,p3i_pair_mask_coeff]
    unfold p3yDifferenceMask
    rw [p3g_address_even]
    exact p3y_sign_sub _ _ _

theorem p3y_signed_distance_exact (σ τ : TreeN → Bool) (A : V) :
    δ (R (T σ A)) (R (T τ A)) = (omegaRealTwo*omegaRealTwo)*E (M (p3yDifferenceMask σ τ) A) (M (p3yDifferenceMask σ τ) A) := by
  unfold r73HaarSqDist omegaHaarCompletion_difference
  rw [← p3h_pair_realize_neg,← p3h_pair_realize_add,p3y_signed_difference,p3h_pair_realize_scale,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self]
  change (omegaRealTwo*omegaRealTwo)*E (T σ (M (p3yDifferenceMask σ τ) A)) (T σ (M (p3yDifferenceMask σ τ) A)) = _
  rw [p3v_signed_pair]

theorem p3y_signed_distance_bound (σ τ : TreeN → Bool) (A : V) :
    δ (R (T σ A)) (R (T τ A)) ≤ (omegaRealTwo*omegaRealTwo)*E A A := by
  rw [p3y_signed_distance_exact]
  exact TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _) (p3j_mask_contraction o b x ρ _ A)

theorem p3y_mask_subset (s t : TreeN → Bool) (h : ∀ i, s i = true → t i = true) (A : V) : M s (M t A) = M s A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (M s (M t A)) i = c (M s A) i
  rw [p3i_pair_mask_coeff,p3i_pair_mask_coeff,p3i_pair_mask_coeff]
  cases hs : s i with
  | false => rfl
  | true => rw [h i hs] <;> rfl

theorem p3y_mask_subset_energy (s t : TreeN → Bool) (h : ∀ i, s i = true → t i = true) (A : V) :
    E (M s A) (M s A) ≤ E (M t A) (M t A) := by
  have he := p3j_mask_contraction o b x ρ s (M t A)
  rw [p3y_mask_subset o b x ρ s t h A] at he
  exact he

theorem p3y_mask_tail_difference (s : TreeN → Bool) (A : V) :
    A₊ A (A₋ (M s A)) = M (fun i => !(s i)) A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (A₊ A (A₋ (M s A))) i = c (M (fun i => !(s i)) A) i
  rw [p3i_coeff_add,p3i_coeff_neg,p3i_pair_mask_coeff,p3i_pair_mask_coeff]
  try dsimp only
  cases s i with
  | false => change c A i + -𝟘 = c A i; rw [neg_zero,add_zero]
  | true => change c A i + -c A i = 𝟘; exact add_neg_cancel _

theorem p3y_tail_energy (r : TreeN) (A : V) :
    E (M (fun i => !(C r i)) A) (M (fun i => !(C r i)) A) = δ (R A) (R (P r A)) := by
  unfold r73HaarSqDist omegaHaarCompletion_difference
  rw [← p3h_pair_realize_neg,← p3h_pair_realize_add,p3y_mask_tail_difference,← omegaHaarCompletion_pair_self] <;> rfl

end

def p3yPrefixAgreement (σ τ : TreeN → Bool) (r : TreeN) : Prop :=
  ∀ k, TreeN.PathLT (p3gTwice k) (p3gTwice r) → σ k = τ k

theorem p3y_difference_outside (σ τ : TreeN → Bool) (r : TreeN) (h : p3yPrefixAgreement σ τ r) (i : TreeN) :
    p3yDifferenceMask σ τ i = true → !(p3iCutMask (p3gTwice r) i) = true := by
  intro hd
  rcases p3i_index_cases i with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · by_cases hk : TreeN.PathLT (p3gTwice k) (p3gTwice r)
    · unfold p3yDifferenceMask at hd
      rw [p3g_address_even,h k hk,beq_self_eq_true] at hd <;> cases hd
    · unfold p3iCutMask
      rw [decide_eq_false hk] <;> rfl
  · rw [← p3i_even_cut_mask r k]
    by_cases hk : TreeN.PathLT (p3gTwice k) (p3gTwice r)
    · unfold p3yDifferenceMask at hd
      rw [p3g_address_odd,h k hk,beq_self_eq_true] at hd <;> cases hd
    · unfold p3iCutMask
      rw [decide_eq_false hk] <;> rfl

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice
local notation "P" => (fun r => p3iPairMask o b x ρ (p3iCutMask (ev r)))
local notation "δ" => r73HaarSqDist o

theorem p3y_prefix_distance_bound (σ τ : TreeN → Bool) (r : TreeN) (h : p3yPrefixAgreement σ τ r) (A : V) :
    δ (R (T σ A)) (R (T τ A)) ≤ (omegaRealTwo*omegaRealTwo)*δ (R A) (R (P r A)) := by
  rw [p3y_signed_distance_exact,← p3y_tail_energy o b x ρ r A]
  exact TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _)
    (p3y_mask_subset_energy o b x ρ _ _ (p3y_difference_outside σ τ r h) A)

theorem p3y_prefix_agreement_strong (σ : TreeN → TreeN → Bool) (τ : TreeN → Bool)
    (h : ∀ r, ∃ N, ∀ n, TreeN.PathLE N n → p3yPrefixAgreement (σ n) τ r) (A : V) :
    OmegaHaarCompletionConverges o (fun n => R (T (σ n) A)) (R (T τ A)) := by
  apply (r73_haarConverges_iff_sqDist o _ _).2
  intro k
  obtain ⟨r,hr⟩ := (r73_haarConverges_iff_sqDist o _ _).1 (p3h_pair_prefix_converges o b x ρ A) (TreeN.succ (TreeN.succ k))
  have he := hr r (TreeN.le_refl r)
  simp only [← p3i_pair_mask_realizes_projection o b x ρ (ev r) A] at he
  obtain ⟨N,hN⟩ := h r
  refine ⟨N,fun n hn => ?_⟩
  rw [p3g_sqdist_symm o (R (T τ A))]
  apply TreeR.le_trans (p3y_prefix_distance_bound o b x ρ (σ n) τ r (hN n hn) A)
  apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _) he)
  rw [mul_assoc,omegaRealTwo_mul_eq_add (omegaRealTwo*TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k)))),omegaRealFourEps_shift] <;> exact TreeR.le_refl _

theorem p3y_gap_gt_one : (𝟙 : TreeR QStar) < omegaRealTwo*omegaRealTwo := by
  have h : (𝟙 : TreeR QStar) < omegaRealTwo := by
    have he := TreeR.add_lt_add_right (𝟙 : TreeR QStar) TreeR.zero_lt_one
    rw [zero_add] at he
    exact he
  have hp := TreeR.lt_trans (TreeR.zero_lt_one (K := QStar)) h
  have he := TreeR.mul_lt_mul_of_pos_left hp h
  rw [mul_one] at he
  exact TreeR.lt_trans h he

theorem p3y_strong_bit_eventual (σ : TreeN → TreeN → Bool) (τ : TreeN → Bool)
    (h : ∀ A : V, OmegaHaarCompletionConverges o (fun n => R (T (σ n) A)) (R (T τ A))) (i : TreeN) :
    ∃ N, ∀ n, TreeN.PathLE N n → σ n i = τ i := by
  obtain ⟨N,hN⟩ := (r73_haarConverges_iff_sqDist o _ _).1 (h (u (ev i))) TreeN.zero
  refine ⟨N,fun n hn => ?_⟩
  by_cases he : σ n i = τ i
  · exact he
  · have hh := hN n hn
    rw [p3g_sqdist_symm o (R (T τ (u (ev i)))),p3v_signed_reversal_gap o b x ρ (σ n) τ i he,eps_zero,TreeR.ofQ_one] at hh
    exact False.elim (TreeR.not_lt_of_le hh p3y_gap_gt_one)

end

theorem p3y_twice_lt_iff (i r : TreeN) : TreeN.PathLT (p3gTwice i) (p3gTwice r) ↔ TreeN.PathLT i r := by
  constructor
  · intro h
    by_cases hi : TreeN.PathLT i r
    · exact hi
    · exact False.elim ((TreeN.not_lt_of_le (p3g_twice_mono r i (TreeN.le_of_not_lt hi))) h)
  · intro h
    have he := p3g_twice_mono (TreeN.succ i) r (TreeN.succ_le_of_lt h)
    have hl : TreeN.PathLT (p3gTwice i) (p3gTwice (TreeN.succ i)) :=
      TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)
    exact TreeN.lt_of_lt_of_le hl he

theorem p3y_eventual_prefix (σ : TreeN → TreeN → Bool) (τ : TreeN → Bool)
    (h : ∀ i, ∃ N, ∀ n, TreeN.PathLE N n → σ n i = τ i) (r : TreeN) :
    ∃ N, ∀ n, TreeN.PathLE N n → p3yPrefixAgreement (σ n) τ r := by
  induction r with
  | nil =>
    refine ⟨TreeN.zero,fun n hn i hi => ?_⟩
    exact False.elim (TreeN.not_lt_zero _ hi)
  | cons a r ih =>
    cases a
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := h r
    refine ⟨TreeN.maxN N M,fun n hn i hi => ?_⟩
    have hir := (p3y_twice_lt_iff i (TreeN.succ r)).1 hi
    rcases TreeN.lt_or_eq_or_gt i r with hlt | he | hgt
    · exact hN n (TreeN.le_of_maxN_le_left hn) i ((p3y_twice_lt_iff i r).2 hlt)
    · rw [he]
      exact hM n (TreeN.le_of_maxN_le_right hn)
    · exact False.elim ((TreeN.not_lt_of_le (TreeN.succ_le_of_lt hgt)) hir)

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "T" => p3vSignedJ o b x ρ

theorem p3y_signed_strong_iff (σ : TreeN → TreeN → Bool) (τ : TreeN → Bool) :
    (∀ A : V, OmegaHaarCompletionConverges o (fun n => R (T (σ n) A)) (R (T τ A))) ↔
    (∀ i, ∃ N, ∀ n, TreeN.PathLE N n → σ n i = τ i) := by
  constructor
  · intro h i
    exact p3y_strong_bit_eventual o b x ρ σ τ h i
  · intro h A
    exact p3y_prefix_agreement_strong o b x ρ σ τ (p3y_eventual_prefix σ τ h) A

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3yDifferenceMask
#print axioms LocalStar.Rootless.p3y_signed_difference
#print axioms LocalStar.Rootless.p3y_signed_distance_exact
#print axioms LocalStar.Rootless.p3y_signed_distance_bound
#print axioms LocalStar.Rootless.p3y_mask_subset
#print axioms LocalStar.Rootless.p3y_mask_subset_energy
#print axioms LocalStar.Rootless.p3y_mask_tail_difference
#print axioms LocalStar.Rootless.p3y_tail_energy
#print axioms LocalStar.Rootless.p3yPrefixAgreement
#print axioms LocalStar.Rootless.p3y_difference_outside
#print axioms LocalStar.Rootless.p3y_prefix_distance_bound
#print axioms LocalStar.Rootless.p3y_prefix_agreement_strong
#print axioms LocalStar.Rootless.p3y_gap_gt_one
#print axioms LocalStar.Rootless.p3y_strong_bit_eventual
#print axioms LocalStar.Rootless.p3y_twice_lt_iff
#print axioms LocalStar.Rootless.p3y_eventual_prefix
#print axioms LocalStar.Rootless.p3y_signed_strong_iff
