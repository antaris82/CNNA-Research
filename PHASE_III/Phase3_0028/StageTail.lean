import Phase3_0027.SignedStages
import Phase3_0026.ConjugatedResponse
import Phase3_0010.PresentedClosure

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "D" => p3vDiagonal o b x ρ
local notation "G" => p3zPlaneRotation o b x ρ
local notation "S" => p3aaSignedPlane o b x ρ
local notation "ev" => p3gTwice
local notation "od" => (fun n => TreeN.succ (p3gTwice n))
local notation "P" => (fun r => p3iPairMask o b x ρ (p3iCutMask (ev r)))
local notation "δ" => r73HaarSqDist o
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ

private theorem p3ab_difference_realizes (A B : V) : R (A₊ A (A₋ B)) = omegaHaarCompletion_difference o (R A) (R B) := by
  unfold omegaHaarCompletion_difference
  rw [p3h_pair_realize_add,p3h_pair_realize_neg]

theorem p3ab_skew_isometry_distance (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A B, E (T A) (T B) = E A B) (A B : V) : δ (R (T A)) (R (T B)) = δ (R A) (R B) := by
  unfold r73HaarSqDist
  rw [← p3ab_difference_realizes o b x ρ (T A) (T B),← p3z_skew_neg o b x ρ T hs,
    ← p3z_skew_add o b x ρ T hs,← p3ab_difference_realizes o b x ρ A B,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  exact hi _ _

theorem p3ab_agreement_distance_bound (T U : V → V)
    (ht : ∀ A B, δ (R (T A)) (R (T B)) = δ (R A) (R B))
    (hu : ∀ A B, δ (R (U A)) (R (U B)) = δ (R A) (R B))
    (A B : V) (he : T B = U B) :
    δ (R (T A)) (R (U A)) ≤ omegaRealTwo*δ (R A) (R B)+omegaRealTwo*δ (R A) (R B) := by
  have h := p3j_sqdist_triangle_bound o (R (T A)) (R (T B)) (R (U A))
  rw [ht,he,hu,p3g_sqdist_symm o (R B) (R A)] at h
  exact h

theorem p3ab_cut_coeff_zero (r k : TreeN) (h : TreeN.PathLE r k) (A : V) :
    c (P r A) (ev k) = 𝟘 ∧ c (P r A) (od k) = 𝟘 := by
  have hn := TreeN.not_lt_of_le (p3g_twice_mono r k h)
  have he : p3iCutMask (ev r) (ev k) = false := by
    unfold p3iCutMask
    rw [decide_eq_false hn]
  constructor
  · change c (P r A) (ev k) = 𝟘
    rw [p3i_pair_mask_coeff,he] <;> rfl
  · change c (P r A) (TreeN.succ (ev k)) = 𝟘
    rw [p3i_pair_mask_coeff,← p3i_even_cut_mask r k,he] <;> rfl

theorem p3ab_signed_prefix_equal (σ τ : TreeN → Bool) (r : TreeN)
    (h : ∀ k, TreeN.PathLT k r → σ k = τ k) (A : V) : Jσ σ (P r A) = Jσ τ (P r A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (Jσ σ (P r A)) i = c (Jσ τ (P r A)) i
  rcases p3i_index_cases i with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [p3v_signed_coeff_even,p3v_signed_coeff_even]
    by_cases hk : TreeN.PathLT k r
    · rw [h k hk]
    · simp only [(p3ab_cut_coeff_zero o b x ρ r k (TreeN.le_of_not_lt hk) A).2,mul_zero]
  · rw [p3v_signed_coeff_odd,p3v_signed_coeff_odd]
    by_cases hk : TreeN.PathLT k r
    · rw [h k hk]
    · simp only [(p3ab_cut_coeff_zero o b x ρ r k (TreeN.le_of_not_lt hk) A).1,mul_zero]

theorem p3ab_cross_prefix_fixed (σ : TreeN → Bool) (r n : TreeN) (h : TreeN.PathLE r n)
    (a d : TreeR QStar) (A : V) : S σ (od n) (ev (TreeN.succ n)) a d (P r A) = Jσ σ (P r A) := by
  have hn := p3ab_cut_coeff_zero o b x ρ r n h A
  have hm := p3ab_cut_coeff_zero o b x ρ r (TreeN.succ n) (TreeN.le_trans h (TreeN.le_of_lt (TreeN.lt_succ_self n))) A
  let B := D (p3vOddMask σ) (P r A)
  have he : c B (ev n) = 𝟘 := by
    dsimp only [B]
    rw [p3v_diagonal_coeff,hn.1,mul_zero]
  have ho : c B (od n) = 𝟘 := by
    dsimp only [B]
    rw [p3v_diagonal_coeff,hn.2,mul_zero]
  have he' : c B (ev (TreeN.succ n)) = 𝟘 := by
    dsimp only [B]
    rw [p3v_diagonal_coeff,hm.1,mul_zero]
  have ho' : c B (od (TreeN.succ n)) = 𝟘 := by
    dsimp only [B]
    rw [p3v_diagonal_coeff,hm.2,mul_zero]
  have hj : c (J B) (od n) = 𝟘 := by
    change c (J B) (TreeN.succ (ev n)) = 𝟘
    rw [p3i_pair_J_odd,he]
  have hj' : c (J B) (ev (TreeN.succ n)) = 𝟘 := by
    rw [p3i_pair_J_even,ho',neg_zero]
  change D (p3vOddMask σ) (G (od n) (ev (TreeN.succ n)) a d (J (G (od n) (ev (TreeN.succ n)) a (-d) B))) = D (p3vOddMask σ) (J B)
  rw [p3z_plane_rotation_fixed o b x ρ _ _ (p3aa_cross_indices_ne n) a (-d) B ho he',
    p3z_plane_rotation_fixed o b x ρ _ _ (p3aa_cross_indices_ne n) a d (J B) hj hj']

def p3abStageSegment (σ τ : TreeN → Bool) (n : TreeN) (a d : TreeR QStar) (A : V) : V :=
  if p3aaParityDebt σ τ (TreeN.succ n) then S (p3aaStage σ τ n) (od n) (ev (TreeN.succ n)) a d A
  else Jσ (p3aaStage σ τ n) A

local notation "B" => p3abStageSegment o b x ρ

theorem p3ab_segment_start (σ τ : TreeN → Bool) (n : TreeN) (A : V) : B σ τ n 𝟙 𝟘 A = Jσ (p3aaStage σ τ n) A := by
  unfold p3abStageSegment
  cases h : p3aaParityDebt σ τ (TreeN.succ n)
  · rfl
  · exact p3aa_signed_plane_start o b x ρ _ _ _ (p3aa_cross_indices_ne n) A

theorem p3ab_segment_end (σ τ : TreeN → Bool) (n : TreeN) (A : V) : B σ τ n (-𝟙) 𝟘 A = Jσ (p3aaStage σ τ (TreeN.succ n)) A := by
  unfold p3abStageSegment
  cases h : p3aaParityDebt σ τ (TreeN.succ n)
  · change Jσ (p3aaStage σ τ n) A = _
    rw [p3aa_stage_step_stay σ τ n h]
  · exact p3aa_stage_step_response o b x ρ σ τ n h A

theorem p3ab_segment_skew (σ τ : TreeN → Bool) (n : TreeN) (a d : TreeR QStar) (A C : V) :
    E (B σ τ n a d A) C = -E A (B σ τ n a d C) := by
  unfold p3abStageSegment
  cases p3aaParityDebt σ τ (TreeN.succ n)
  · exact p3v_signed_skew o b x ρ _ A C
  · exact p3aa_signed_plane_skew o b x ρ _ _ _ a d A C

theorem p3ab_segment_pair (σ τ : TreeN → Bool) (n : TreeN) (a d : TreeR QStar) (hc : a*a+d*d = 𝟙) (A C : V) :
    E (B σ τ n a d A) (B σ τ n a d C) = E A C := by
  unfold p3abStageSegment
  cases p3aaParityDebt σ τ (TreeN.succ n)
  · exact p3v_signed_pair o b x ρ _ A C
  · exact p3aa_signed_plane_pair o b x ρ _ _ _ (p3aa_cross_indices_ne n) a d hc A C

theorem p3ab_segment_square (σ τ : TreeN → Bool) (n : TreeN) (a d : TreeR QStar) (hc : a*a+d*d = 𝟙) (A : V) :
    B σ τ n a d (B σ τ n a d A) = A₋ A := by
  unfold p3abStageSegment
  cases p3aaParityDebt σ τ (TreeN.succ n)
  · exact p3v_signed_square o b x ρ _ A
  · exact p3aa_signed_plane_square o b x ρ _ _ _ (p3aa_cross_indices_ne n) a d hc A

theorem p3ab_segment_prefix (σ τ : TreeN → Bool) (r n : TreeN) (h : TreeN.PathLE r n) (a d : TreeR QStar) (A : V) :
    B σ τ n a d (P r A) = Jσ τ (P r A) := by
  have he := p3ab_signed_prefix_equal o b x ρ (p3aaStage σ τ n) τ r
    (fun k hk => p3aa_stage_prefix σ τ n k (TreeN.lt_of_lt_of_le hk h)) A
  unfold p3abStageSegment
  cases p3aaParityDebt σ τ (TreeN.succ n)
  · exact he
  · change S (p3aaStage σ τ n) (od n) (ev (TreeN.succ n)) a d (P r A) = _
    rw [p3ab_cross_prefix_fixed o b x ρ _ r n h]
    exact he

theorem p3ab_segment_tail_bound (σ τ : TreeN → Bool) (r n : TreeN) (h : TreeN.PathLE r n)
    (a d : TreeR QStar) (hc : a*a+d*d = 𝟙) (A : V) :
    δ (R (B σ τ n a d A)) (R (Jσ τ A)) ≤ omegaRealTwo*δ (R A) (R (P r A))+omegaRealTwo*δ (R A) (R (P r A)) := by
  exact p3ab_agreement_distance_bound o b x ρ (B σ τ n a d) (Jσ τ)
    (p3ab_skew_isometry_distance o b x ρ (B σ τ n a d) (p3ab_segment_skew o b x ρ σ τ n a d) (p3ab_segment_pair o b x ρ σ τ n a d hc))
    (p3v_signed_distance o b x ρ τ) A (P r A) (p3ab_segment_prefix o b x ρ σ τ r n h a d A)

theorem p3ab_segment_uniform_tail (σ τ : TreeN → Bool) (A : V) (k : TreeN) :
    ∃ r, ∀ n, TreeN.PathLE r n → ∀ a d : TreeR QStar, a*a+d*d = 𝟙 →
      δ (R (B σ τ n a d A)) (R (Jσ τ A)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨r,hr⟩ := (r73_haarConverges_iff_sqDist o _ _).1 (p3h_pair_prefix_converges o b x ρ A) (TreeN.succ (TreeN.succ k))
  have he := hr r (TreeN.le_refl r)
  -- Distanzrichtung delta (R A) (R (P r A)) liegt aus der Praefixkonvergenz bereits vor
  simp only [← p3i_pair_mask_realizes_projection o b x ρ (ev r) A] at he
  have htwo : 𝟘 ≤ omegaRealTwo := omegaRealTwo_nonneg
  refine ⟨r,fun n hn a d hc => ?_⟩
  apply TreeR.le_trans (p3ab_segment_tail_bound o b x ρ σ τ r n hn a d hc A)
  have hbound := TreeR.mul_le_mul_of_nonneg_left htwo he
  have hs := TreeR.add_le_add hbound hbound
  rw [omegaRealFourEps_shift] at hs
  exact hs

theorem p3ab_segment_strong (σ τ : TreeN → Bool) (a d : TreeN → TreeR QStar)
    (hc : ∀ n, a n*a n+d n*d n = 𝟙) (A : V) :
    OmegaHaarCompletionConverges o (fun n => R (B σ τ n (a n) (d n) A)) (R (Jσ τ A)) := by
  apply (r73_haarConverges_iff_sqDist o _ _).2
  intro k
  obtain ⟨r,hr⟩ := p3ab_segment_uniform_tail o b x ρ σ τ A k
  refine ⟨r,fun n hn => ?_⟩
  rw [p3g_sqdist_symm o (R (Jσ τ A))]
  exact hr n hn (a n) (d n) (hc n)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ab_skew_isometry_distance
#print axioms LocalStar.Rootless.p3ab_agreement_distance_bound
#print axioms LocalStar.Rootless.p3ab_cut_coeff_zero
#print axioms LocalStar.Rootless.p3ab_signed_prefix_equal
#print axioms LocalStar.Rootless.p3ab_cross_prefix_fixed
#print axioms LocalStar.Rootless.p3abStageSegment
#print axioms LocalStar.Rootless.p3ab_segment_start
#print axioms LocalStar.Rootless.p3ab_segment_end
#print axioms LocalStar.Rootless.p3ab_segment_skew
#print axioms LocalStar.Rootless.p3ab_segment_pair
#print axioms LocalStar.Rootless.p3ab_segment_square
#print axioms LocalStar.Rootless.p3ab_segment_prefix
#print axioms LocalStar.Rootless.p3ab_segment_tail_bound
#print axioms LocalStar.Rootless.p3ab_segment_uniform_tail
#print axioms LocalStar.Rootless.p3ab_segment_strong
