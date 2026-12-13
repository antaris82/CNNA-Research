import Phase3_0190.GenesisFoilResidualRace

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero

theorem ff_foil_joint_affine_segment (p : N) (r u v : H p) (a b : F)
    (hab : a+b = 𝟙) :
    A p r (A p (S p a u) (S p b v)) =
      A p (S p a (A p r u)) (S p b (A p r v)) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,left_distrib]
  rw [add_add_add_comm (a * B p z r) (a * B p z u) (b * B p z r) (b * B p z v),
    ← right_distrib,hab,one_mul]

theorem ff_foil_residual_segment_both (p : N) (T : H p → H p) (L R : OmegaHaarAnchorIndex)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ a x, T (S p a x) = S p a (T x)) (r u v : H p)
    (hu : P p L (T (A p r u)) ≠ Z p ∧ P p R (T (A p r u)) = Z p)
    (hv : P p L (T (A p r v)) = Z p ∧ P p R (T (A p r v)) ≠ Z p)
    (a b : F) (hab : a+b = 𝟙) (hna : a ≠ 𝟘) (hnb : b ≠ 𝟘) :
    P p L (T (A p r (A p (S p a u) (S p b v)))) ≠ Z p ∧
      P p R (T (A p r (A p (S p a u) (S p b v)))) ≠ Z p := by
  rw [ff_foil_joint_affine_segment p r u v a b hab]
  constructor
  · rw [ha (S p a (A p r u)) (S p b (A p r v)),hs a (A p r u),hs b (A p r v),
      omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,hv.1,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
    exact ff_foil_nonzero_scaled_vector p a _ hna hu.1
  · rw [ha (S p a (A p r u)) (S p b (A p r v)),hs a (A p r u),hs b (A p r v),
      omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,hu.2,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    exact ff_foil_nonzero_scaled_vector p b _ hnb hv.2

theorem ff_foil_affine_line_two_zeros (p : N) (r v : H p) (a b : F)
    (hab : a ≠ b) (ha : A p r (S p a v) = Z p) (hb : A p r (S p b v) = Z p) :
    r = Z p ∧ v = Z p := by
  have hz (z : H p) : B p z r = 𝟘 ∧ B p z v = 𝟘 := by
    have h₁ := congrArg (B p z) ha
    have h₂ := congrArg (B p z) hb
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_zero_right] at h₁ h₂
    have he : a*B p z v = b*B p z v := add_left_cancel (h₁.trans h₂.symm)
    have hp : (a + -b)*B p z v = 𝟘 := by
      rw [right_distrib,neg_mul,he,add_neg_cancel]
    have hne : a + -b ≠ 𝟘 := fun h => hab (eq_of_add_neg_eq_zero h)
    have hv : B p z v = 𝟘 := by
      apply TreeR.eq_of_not_not_eq
      intro hn
      exact TreeR.mul_ne_zero' hne hn hp
    rw [hv,mul_zero,add_zero] at h₁
    exact ⟨h₁,hv⟩
  constructor
  · apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_zero_right]
    exact (hz z).1
  · apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_zero_right]
    exact (hz z).2

private theorem foil_line_not_two_zeros (p : N) (r v : H p)
    (hw : ∃ t : F, A p r (S p t v) ≠ Z p) (a b : F)
    (hab : a ≠ b) (ha : A p r (S p a v) = Z p) (hb : A p r (S p b v) = Z p) : False := by
  obtain ⟨hr,hv⟩ := ff_foil_affine_line_two_zeros p r v a b hab ha hb
  obtain ⟨t,ht⟩ := hw
  apply ht
  rw [hr,hv,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem ff_foil_affine_three_point_no_cover (p : N) (r u s v : H p)
    (hL : ∃ t : F, A p r (S p t u) ≠ Z p)
    (hR : ∃ t : F, A p s (S p t v) ≠ Z p)
    (a b c : F) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ((A p r (S p a u) = Z p ∨ A p s (S p a v) = Z p) ∧
       (A p r (S p b u) = Z p ∨ A p s (S p b v) = Z p) ∧
       (A p r (S p c u) = Z p ∨ A p s (S p c v) = Z p)) := by
  intro h
  cases h.1 with
  | inl ha =>
    cases h.2.1 with
    | inl hb => exact foil_line_not_two_zeros p r u hL a b hab ha hb
    | inr hb =>
      cases h.2.2 with
      | inl hc => exact foil_line_not_two_zeros p r u hL a c hac ha hc
      | inr hc => exact foil_line_not_two_zeros p s v hR b c hbc hb hc
  | inr ha =>
    cases h.2.1 with
    | inr hb => exact foil_line_not_two_zeros p s v hR a b hab ha hb
    | inl hb =>
      cases h.2.2 with
      | inl hc => exact foil_line_not_two_zeros p r u hL b c hbc hb hc
      | inr hc => exact foil_line_not_two_zeros p s v hR a c hac ha hc

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_joint_affine_segment
#print axioms LocalStar.Rootless.ff_foil_residual_segment_both
#print axioms LocalStar.Rootless.ff_foil_affine_line_two_zeros
#print axioms LocalStar.Rootless.ff_foil_affine_three_point_no_cover
