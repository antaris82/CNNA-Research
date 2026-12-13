import Phase3_0055.CompressedReturn

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "P" => p3bdProjector o b x ρ
local notation "Q" => p3beResidual o b x ρ

theorem p3bf_right_inverse_adjoint (S T : H → H)
    (ht : ∀ X Y, E (T X) (T Y) = E X Y) (hi : ∀ Y, T (S Y) = Y) (X Y : H) :
    E (T X) Y = E X (S Y) := by
  calc
    E (T X) Y = E (T X) (T (S Y)) := by rw [hi]
    _ = _ := ht X (S Y)

theorem p3bf_adjoint_isometry_left_inverse (S T : H → H)
    (ht : ∀ X Y, E (T X) (T Y) = E X Y) (ha : ∀ X Y, E (T X) Y = E X (S Y)) (X : H) : S (T X) = X := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  exact (ha Y (T X)).symm.trans (ht Y X)

theorem p3bf_return_pair (S T : H → H)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) (A B : V) :
    E (R A) (P (S (P (T (R B))))) = E (P (T (R A))) (P (T (R B))) := by
  calc
    E (R A) (P (S (P (T (R B))))) = E (P (R A)) (S (P (T (R B)))) :=
      (p3bd_projector_selfAdjoint o b x ρ _ _).symm
    _ = E (R A) (S (P (T (R B)))) := by rw [p3be_projector_fixed]
    _ = E (T (R A)) (P (T (R B))) := (ha _ _).symm
    _ = _ := (r179Projected_pair o P (p3bd_projector_selfAdjoint o b x ρ)
      (p3bd_projector_idem o b x ρ) _ _).symm

theorem p3bf_return_bilinear_budget (S T : H → H)
    (ht : ∀ X Y, E (T X) (T Y) = E X Y) (ha : ∀ X Y, E (T X) Y = E X (S Y)) (A B : V) :
    E (R A) (R B) = E (R A) (P (S (P (T (R B))))) + E (Q (T (R A))) (Q (T (R B))) := by
  rw [p3bf_return_pair o b x ρ S T ha A B]
  exact (ht (R A) (R B)).symm.trans (p3be_pair_split o b x ρ _ _)

theorem p3bf_return_nonneg (S T : H → H)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) (A : V) :
    𝟘 ≤ E (R A) (P (S (P (T (R A))))) := by
  rw [p3bf_return_pair o b x ρ S T ha A A]
  exact omegaHaarCompletion_pair_nonneg o _

theorem p3bf_return_le (S T : H → H)
    (ht : ∀ X Y, E (T X) (T Y) = E X Y) (ha : ∀ X Y, E (T X) Y = E X (S Y)) (A : V) :
    E (R A) (P (S (P (T (R A))))) ≤ E (R A) (R A) := by
  have h := p3bf_return_bilinear_budget o b x ρ S T ht ha A A
  rw [h]
  have hle := TreeR.add_le_add_left (E (R A) (P (S (P (T (R A)))))) (omegaHaarCompletion_pair_nonneg o (Q (T (R A))))
  rw [add_zero] at hle
  exact hle

theorem p3bf_return_symmetric (S T : H → H)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) (A B : V) :
    E (R A) (P (S (P (T (R B))))) = E (R B) (P (S (P (T (R A))))) := by
  rw [p3bf_return_pair o b x ρ S T ha A B,p3bf_return_pair o b x ρ S T ha B A]
  exact omegaHaarCompletion_pair_comm o _ _

theorem p3bf_residual_zero_iff_image (X : H) : Q X = omegaHaarCompletion_zero o ↔ P X = X := by
  change omegaHaarCompletion_difference o X (P X) = omegaHaarCompletion_zero o ↔ P X = X
  constructor
  · intro h
    exact ((omegaHaarCompletion_difference_zero_iff o _ _).mp h).symm
  · intro h
    exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr h.symm

theorem p3bf_return_iff_image (S T : H → H)
    (ht : ∀ X Y, E (T X) (T Y) = E X Y) (ha : ∀ X Y, E (T X) Y = E X (S Y)) (A : V) :
    P (S (P (T (R A)))) = R A ↔ P (T (R A)) = T (R A) := by
  constructor
  · intro h
    have hb := p3bf_return_bilinear_budget o b x ρ S T ht ha A A
    rw [h] at hb
    have hz : E (Q (T (R A))) (Q (T (R A))) = 𝟘 := by
      apply CRing.add_left_cancel (a := E (R A) (R A))
      rw [← hb,add_zero]
    have hp := (omegaHaarCompletion_pair_self_zero o _).mp hz
    have hq : Q (T (R A)) = omegaHaarCompletion_zero o :=
      omegaHaarNamedEnergyCompletion_pinned_injective o (hp.trans (omegaHaarCompletion_zero_pinned o).symm)
    exact (p3bf_residual_zero_iff_image o b x ρ _).mp hq
  · intro h
    rw [h,p3bf_adjoint_isometry_left_inverse o S T ht ha,p3be_projector_fixed]

theorem p3bf_projector_image_iff (X : H) : P X = X ↔ ∃ A : V, R A = X := by
  constructor
  · intro h
    exact ⟨p3bdComponentMap o b x ρ X,h⟩
  · intro h
    rcases h with ⟨A,hA⟩
    rw [← hA,p3be_projector_fixed]

theorem p3bf_inverse_return_iff_image (S T : H → H)
    (ht : ∀ X Y, E (T X) (T Y) = E X Y) (hi : ∀ Y, T (S Y) = Y) (A : V) :
    P (S (P (T (R A)))) = R A ↔ ∃ B : V, R B = T (R A) :=
  (p3bf_return_iff_image o b x ρ S T ht (p3bf_right_inverse_adjoint o S T ht hi) A).trans
    (p3bf_projector_image_iff o b x ρ _)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bf_right_inverse_adjoint
#print axioms LocalStar.Rootless.p3bf_adjoint_isometry_left_inverse
#print axioms LocalStar.Rootless.p3bf_return_pair
#print axioms LocalStar.Rootless.p3bf_return_bilinear_budget
#print axioms LocalStar.Rootless.p3bf_return_nonneg
#print axioms LocalStar.Rootless.p3bf_return_le
#print axioms LocalStar.Rootless.p3bf_return_symmetric
#print axioms LocalStar.Rootless.p3bf_residual_zero_iff_image
#print axioms LocalStar.Rootless.p3bf_return_iff_image
#print axioms LocalStar.Rootless.p3bf_projector_image_iff
#print axioms LocalStar.Rootless.p3bf_inverse_return_iff_image
