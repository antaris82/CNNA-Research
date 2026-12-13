import Phase3_0035.LimitProbe
import Phase3_0030.RotationChord

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "D" => p3vDiagonal o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "F" => (omegaRealTwo*omegaRealTwo)

theorem p3ak_mask_diagonal_fixed (s : TreeN → Bool) (A : V) : D s (M s A) = M s A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (M s A)) i = c (M s A) i
  rw [p3v_diagonal_coeff,p3i_pair_mask_coeff]
  cases hs : s i
  · change (-𝟙 : TreeR QStar)*𝟘 = 𝟘
    rw [mul_zero]
  · change (𝟙 : TreeR QStar)*c A i = c A i
    rw [one_mul]

theorem p3ak_mask_diagonal_neg (s t : TreeN → Bool) (h : ∀ i, t i = true → s i = false) (A : V) :
    D s (M t A) = A₋ (M t A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (M t A)) i = c (A₋ (M t A)) i
  rw [p3v_diagonal_coeff,p3i_coeff_neg,p3i_pair_mask_coeff]
  cases ht : t i
  · change p3iSign (s i)*𝟘 = -𝟘
    rw [mul_zero,neg_zero]
  · rw [h i ht]
    change (-𝟙 : TreeR QStar)*c A i = -c A i
    rw [neg_mul,one_mul]

theorem p3ak_disjoint_masks_orthogonal (s t : TreeN → Bool) (h : ∀ i, t i = true → s i = false) (A B : V) :
    E (M s A) (M t B) = 𝟘 := by
  have he := p3v_diagonal_pair o b x ρ s (M s A) (M t B)
  rw [p3ak_mask_diagonal_fixed,p3ak_mask_diagonal_neg o b x ρ s t h,p3z_pair_neg_right] at he
  exact r166Real_eq_neg_zero _ he.symm

theorem p3ak_mask_partition (s t : TreeN → Bool) (A : V) :
    M (fun i => s i || t i) A = A₊ (M s A) (M (fun i => !(s i) && t i) A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (M (fun i => s i || t i) A) i = c (A₊ (M s A) (M (fun i => !(s i) && t i) A)) i
  rw [p3i_coeff_add,p3i_pair_mask_coeff,p3i_pair_mask_coeff,p3i_pair_mask_coeff]
  try dsimp only
  cases s i <;> cases t i
  · change (𝟘 : TreeR QStar) = 𝟘+𝟘; rw [zero_add]
  · change c A i = 𝟘+c A i; rw [zero_add]
  · change c A i = c A i+𝟘; rw [add_zero]
  · change c A i = c A i+𝟘; rw [add_zero]

theorem p3ak_orthogonal_energy_add (A B : V) (h : E A B = 𝟘) :
    E (A₊ A B) (A₊ A B) = E A A+E B B := by
  have hs : E B A = 𝟘 := (p3m_pair_symm o b x ρ B A).trans h
  simp only [p3z_pair_add_left,p3h_pair_E_add_right,h,hs,add_zero,zero_add]

theorem p3ak_mask_union_energy (s t : TreeN → Bool) (A : V) :
    E (M (fun i => s i || t i) A) (M (fun i => s i || t i) A) =
      E (M s A) (M s A)+E (M (fun i => !(s i) && t i) A) (M (fun i => !(s i) && t i) A) := by
  rw [p3ak_mask_partition]
  apply p3ak_orthogonal_energy_add
  apply p3ak_disjoint_masks_orthogonal
  intro i hi
  cases hs : s i
  · rfl
  · rw [hs] at hi; change false = true at hi
    cases hi

theorem p3ak_mask_union_bound (s t : TreeN → Bool) (A : V) :
    E (M (fun i => s i || t i) A) (M (fun i => s i || t i) A) ≤
      E (M s A) (M s A)+E (M t A) (M t A) := by
  rw [p3ak_mask_union_energy]
  apply TreeR.add_le_add_left
  apply p3y_mask_subset_energy
  intro i hi
  cases ht : t i
  · cases hs : s i <;> (rw [hs,ht] at hi; change false = true at hi; cases hi)
  · rfl

theorem p3ak_difference_triangle_mask (σ τ υ : Ray Bool) (i : TreeN) :
    p3yDifferenceMask σ υ i = true →
      (p3yDifferenceMask σ τ i || p3yDifferenceMask τ υ i) = true := by
  unfold p3yDifferenceMask
  cases σ (p3gPairAddress i).1 <;> cases τ (p3gPairAddress i).1 <;> cases υ (p3gPairAddress i).1 <;> decide +kernel

theorem p3ak_orbit_squared_triangle (σ τ υ : Ray Bool) (A : V) :
    δ (R (T σ A)) (R (T υ A)) ≤ δ (R (T σ A)) (R (T τ A)) + δ (R (T τ A)) (R (T υ A)) := by
  simp only [p3y_signed_distance_exact]
  rw [← left_distrib]
  apply TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg omegaRealTwo)
  apply TreeR.le_trans (p3y_mask_subset_energy o b x ρ _ _ (p3ak_difference_triangle_mask σ τ υ) A)
  exact p3ak_mask_union_bound o b x ρ _ _ A

theorem p3ak_orbit_sphere (σ : Ray Bool) (A : V) : E (T σ A) (T σ A) = E A A :=
  p3v_signed_pair o b x ρ σ A A

theorem p3ak_mask_all (A : V) : M (fun _ => true) A = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (M (fun _ => true) A) i = c A i
  rw [p3i_pair_mask_coeff] <;> rfl

theorem p3ak_antipodal_mask (σ : Ray Bool) : p3yDifferenceMask σ (fun i => !(σ i)) = fun _ => true := by
  funext i
  unfold p3yDifferenceMask
  change (!(σ (p3gPairAddress i).1 == !(σ (p3gPairAddress i).1))) = true; cases σ (p3gPairAddress i).1 <;> rfl

theorem p3ak_orbit_antipodal_distance (σ : Ray Bool) (A : V) :
    δ (R (T σ A)) (R (T (fun i => !(σ i)) A)) = F*E A A := by
  rw [p3y_signed_distance_exact,p3ak_antipodal_mask,p3ak_mask_all]

theorem p3ak_orbit_antipodal (σ : Ray Bool) (A : V) : T (fun i => !(σ i)) A = A₋ (T σ A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T (fun i => !(σ i)) A) i = c (A₋ (T σ A)) i
  rw [p3i_coeff_neg]
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3v_signed_coeff_even,p3v_signed_coeff_even]
    cases σ n
    · change -(𝟙*c A (TreeN.succ (p3gTwice n))) = -(-((-𝟙)*c A (TreeN.succ (p3gTwice n))))
      rw [one_mul,neg_mul,one_mul,neg_neg]
    · change -((-𝟙)*c A (TreeN.succ (p3gTwice n))) = -(-(𝟙*c A (TreeN.succ (p3gTwice n))))
      rw [neg_mul,one_mul]
  · rw [p3v_signed_coeff_odd,p3v_signed_coeff_odd]
    cases σ n
    · change 𝟙*c A (p3gTwice n) = -((-𝟙)*c A (p3gTwice n))
      rw [neg_mul,one_mul,neg_neg]
    · change (-𝟙)*c A (p3gTwice n) = -(𝟙*c A (p3gTwice n))
      rw [neg_mul,one_mul]

theorem p3ak_orbit_orthogonal_to_probe (σ : Ray Bool) (A : V) : E (T σ A) A = 𝟘 := by
  have he := p3v_signed_skew o b x ρ σ A A
  rw [p3m_pair_symm o b x ρ A (T σ A)] at he
  exact r166Real_eq_neg_zero _ he

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ak_mask_diagonal_fixed
#print axioms LocalStar.Rootless.p3ak_mask_diagonal_neg
#print axioms LocalStar.Rootless.p3ak_disjoint_masks_orthogonal
#print axioms LocalStar.Rootless.p3ak_mask_partition
#print axioms LocalStar.Rootless.p3ak_orthogonal_energy_add
#print axioms LocalStar.Rootless.p3ak_mask_union_energy
#print axioms LocalStar.Rootless.p3ak_mask_union_bound
#print axioms LocalStar.Rootless.p3ak_difference_triangle_mask
#print axioms LocalStar.Rootless.p3ak_orbit_squared_triangle
#print axioms LocalStar.Rootless.p3ak_orbit_sphere
#print axioms LocalStar.Rootless.p3ak_mask_all
#print axioms LocalStar.Rootless.p3ak_antipodal_mask
#print axioms LocalStar.Rootless.p3ak_orbit_antipodal_distance
#print axioms LocalStar.Rootless.p3ak_orbit_antipodal
#print axioms LocalStar.Rootless.p3ak_orbit_orthogonal_to_probe
