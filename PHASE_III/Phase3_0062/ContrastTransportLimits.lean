import Phase3_0061.ContrastDefect

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "M" => p3auBalancedPair o b x ρ
local notation "W" => p3avContrastPlane o b x ρ
local notation "D" => p3atLineDistance o b x ρ
local notation "DS" => p3auSignedDistance o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ

private theorem p3bl_plane_energy (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) (r s : TreeR QStar) :
    E (W σ (M i j) r s) (W σ (M i j) r s) = r*r+s*s := by
  obtain ⟨hr,ht⟩ := p3av_plane_read o b x ρ σ i j hs r s
  change E (W σ (M i j) r s) (A₊ (Aₛ r (J (M i j))) (Aₛ s (T σ (M i j)))) = _
  rw [p3h_pair_E_add_right,p3h_pair_E_scale_right,p3h_pair_E_scale_right,
    p3m_pair_symm o b x ρ (W σ (M i j) r s) (J (M i j)),p3m_pair_symm o b x ρ (W σ (M i j) r s) (T σ (M i j)),hr,ht]

private theorem p3bl_signed_diagonal (σ : TreeN → Bool) (A : V) : E A (T σ A) = 𝟘 := by
  have he := p3au_signed_hermitian_transport o b x ρ σ A A
  have hh := congrArg Prod.snd he
  change E (T σ A) A = E (J (p3vDiagonal o b x ρ (p3vOddMask σ) A)) (p3vDiagonal o b x ρ (p3vOddMask σ) A) at hh
  rw [p3h_pair_J_diagonal_zero] at hh
  exact (p3m_pair_symm o b x ρ A (T σ A)).trans hh

theorem p3bl_contrast_two_distances (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) (r s : TreeR QStar) :
    let A := M i j
    let X := W σ A r s
    D A X*D A X = s*s ∧ DS σ A X*DS σ A X = r*r := by
  dsimp only
  let A := M i j
  let X := W σ A r s
  have hu : E A A = 𝟙 := p3au_balanced_unit o b x ρ i j (fun he => hs (congrArg σ he))
  have hj : E A (J A) = 𝟘 := (p3m_pair_symm o b x ρ A (J A)).trans (p3h_pair_J_diagonal_zero o b x ρ A)
  have hx : E A X = 𝟘 := by
    change E A (A₊ (Aₛ r (J A)) (Aₛ s (T σ A))) = 𝟘
    rw [p3h_pair_E_add_right,p3h_pair_E_scale_right,p3h_pair_E_scale_right,hj,p3bl_signed_diagonal o b x ρ σ A,mul_zero,mul_zero,add_zero]
  obtain ⟨hr,ht⟩ := p3av_plane_read o b x ρ σ i j hs r s
  have he : E X X = r*r+s*s := p3bl_plane_energy o b x ρ σ i j hs r s
  have h1 := p3at_line_distance_square o b x ρ A X hu
  have h2 := p3au_signed_distance_square o b x ρ σ A X hu
  change (E A X*E A X+E (J A) X*E (J A) X)+D A X*D A X = E X X at h1
  change (E A X*E A X+E (T σ A) X*E (T σ A) X)+DS σ A X*DS σ A X = E X X at h2
  rw [hx,zero_mul,zero_add,show E (J A) X = r from hr,he] at h1
  rw [hx,zero_mul,zero_add,show E (T σ A) X = s from ht,he,add_comm (r*r) (s*s)] at h2
  exact ⟨CRing.add_left_cancel h1,CRing.add_left_cancel h2⟩

theorem p3bl_contrast_two_distance_energy (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) (r s : TreeR QStar) :
    let A := M i j
    let X := W σ A r s
    D A X*D A X+DS σ A X*DS σ A X = E X X := by
  dsimp only
  obtain ⟨hr,ht⟩ := p3bl_contrast_two_distances o b x ρ σ i j hs r s
  rw [hr,ht,p3bl_plane_energy o b x ρ σ i j hs]
  exact add_comm _ _

theorem p3bl_contrast_two_distance_rigidity (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) (r s t v : TreeR QStar)
    (h₁ : D (M i j) (W σ (M i j) r s) = D (M i j) (W σ (M i j) t v))
    (h₂ : DS σ (M i j) (W σ (M i j) r s) = DS σ (M i j) (W σ (M i j) t v)) :
    E (W σ (M i j) r s) (W σ (M i j) r s) = E (W σ (M i j) t v) (W σ (M i j) t v) := by
  rw [← p3bl_contrast_two_distance_energy o b x ρ σ i j hs r s,← p3bl_contrast_two_distance_energy o b x ρ σ i j hs t v,h₁,h₂]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bl_contrast_two_distances
#print axioms LocalStar.Rootless.p3bl_contrast_two_distance_energy
#print axioms LocalStar.Rootless.p3bl_contrast_two_distance_rigidity
