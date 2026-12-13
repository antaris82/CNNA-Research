import Phase3_0030.RealRotation
import Rootless_Global.G603MarkedShellSpinAction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

local notation "ev" => p3gTwice
local notation "od" => (fun n => TreeN.succ (p3gTwice n))
private theorem p3ad_difference_alg_cert : polyCheck ((PE.var i0+(PE.var i1*PE.var i5+PE.var i2*PE.var i6))+ -(PE.var i0+(PE.var i3*PE.var i5+PE.var i4*PE.var i6))) ((PE.var i1+ -(PE.var i3))*PE.var i5+(PE.var i2+ -(PE.var i4))*PE.var i6) = true := by decide +kernel

private theorem p3ad_difference_alg (z a d f g x y : TreeR QStar) : (z+(a*x+d*y))+ -(z+(f*x+g*y)) = (a+ -f)*x+(d+ -g)*y :=
  polyCheck_sound (ρ := lookup [z,a,d,f,g,x,y]) p3ad_difference_alg_cert

private theorem p3ad_chord_neg_alg_cert : polyCheck ((PE.var i0+ -(PE.var i2))*(PE.var i0+ -(PE.var i2))+((-(PE.var i1))+ -(-(PE.var i3)))*((-(PE.var i1))+ -(-(PE.var i3)))) ((PE.var i0+ -(PE.var i2))*(PE.var i0+ -(PE.var i2))+(PE.var i1+ -(PE.var i3))*(PE.var i1+ -(PE.var i3))) = true := by decide +kernel

private theorem p3ad_chord_neg_alg (a d f g : TreeR QStar) : (a+ -f)*(a+ -f)+((-d)+ -(-g))*((-d)+ -(-g)) = (a+ -f)*(a+ -f)+(d+ -g)*(d+ -g) :=
  polyCheck_sound (ρ := lookup [a,d,f,g]) p3ad_chord_neg_alg_cert

def p3adChord (a d f g : TreeR QStar) : TreeR QStar := (a+ -f)*(a+ -f)+(d+ -g)*(d+ -g)

theorem p3ad_chord_nonneg (a d f g : TreeR QStar) : 𝟘 ≤ p3adChord a d f g := by
  unfold p3adChord
  have he := TreeR.add_le_add (omegaReal_square_nonneg (a+ -f)) (omegaReal_square_nonneg (d+ -g))
  rw [zero_add] at he
  exact he

theorem p3ad_chord_neg (a d f g : TreeR QStar) : p3adChord a (-d) f (-g) = p3adChord a d f g :=
  p3ad_chord_neg_alg a d f g

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "M" => (fun m => p3iPairMask o b x ρ (p3adShiftMask m))
local notation "G" => p3adRealRotation o b x ρ
local notation "K" => p3adQuarter o b x ρ
local notation "δ" => r73HaarSqDist o

theorem p3ad_quarter_real (m : TreeN → Bool) (A : V) : K m A = G m 𝟘 𝟙 A := by
  unfold p3adQuarter
  exact (p3ad_rotation_named o b x ρ m _ _ _ A).symm

theorem p3ad_rotation_half_mask (m : TreeN → Bool) (A : V) : G m (-𝟙) 𝟘 (M m A) = A₋ (M m A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G m (-𝟙) 𝟘 (M m A)) i = c (A₋ (M m A)) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (G m (-𝟙) 𝟘 (M m A)) TreeN.zero = c (A₋ (M m A)) TreeN.zero
      simp only [p3ad_rotation_zero,p3i_coeff_neg,p3i_pair_mask_coeff,p3ad_mask_zero]
      change (𝟘 : TreeR QStar) = -𝟘
      rw [neg_zero]
    | cons u n =>
      cases u
      change c (G m (-𝟙) 𝟘 (M m A)) (ev (TreeN.succ n)) = c (A₋ (M m A)) (ev (TreeN.succ n))
      simp only [p3ad_rotation_even,p3i_coeff_neg,p3i_pair_mask_coeff,p3ad_mask_even,p3ad_mask_odd]
      cases m n
      · change (𝟘 : TreeR QStar) = -𝟘; rw [neg_zero]
      · rw [neg_mul,one_mul,zero_mul,add_zero]; rfl
  · simp only [p3ad_rotation_odd,p3i_coeff_neg,p3i_pair_mask_coeff,p3ad_mask_even,p3ad_mask_odd]
    cases m n
    · change (𝟘 : TreeR QStar) = -𝟘; rw [neg_zero]
    · rw [neg_mul,one_mul,zero_mul,neg_zero,add_zero]; rfl

theorem p3ad_quarter_square_mask (m : TreeN → Bool) (A : V) : K m (K m (M m A)) = A₋ (M m A) := by
  rw [p3ad_quarter_real o b x ρ m (K m (M m A)),p3ad_quarter_real o b x ρ m (M m A),p3ad_rotation_comp]
  have he : (𝟘 : TreeR QStar)*𝟘+ -(𝟙*𝟙) = -𝟙 := by rw [zero_mul,one_mul,zero_add]
  have hf : (𝟘 : TreeR QStar)*𝟙+𝟙*𝟘 = 𝟘 := by rw [zero_mul,mul_zero,add_zero]
  rw [he,hf]
  exact p3ad_rotation_half_mask o b x ρ m A

private theorem p3ad_zero_one_circle : (𝟘 : TreeR QStar)*𝟘+𝟙*𝟙 = 𝟙 := by rw [zero_mul,one_mul,zero_add]

theorem p3ad_quarter_energy (m : TreeN → Bool) (A : V) : E (K m A) (K m A) = E A A := by
  rw [p3ad_quarter_real]
  exact p3ad_rotation_energy o b x ρ m 𝟘 𝟙 p3ad_zero_one_circle A

theorem p3ad_quarter_orthogonal (m : TreeN → Bool) (A : V) : E (M m A) (K m (M m A)) = 𝟘 := by
  have he : E (K m (M m A)) (K m (K m (M m A))) = E (M m A) (K m (M m A)) := by
    have hp := p3ad_rotation_pair o b x ρ m 𝟘 𝟙 p3ad_zero_one_circle (M m A) (K m (M m A))
    rw [← p3ad_quarter_real o b x ρ m (M m A),← p3ad_quarter_real o b x ρ m (K m (M m A))] at hp
    exact hp
  rw [p3ad_quarter_square_mask,p3z_pair_neg_right,p3m_pair_symm o b x ρ (K m (M m A)) (M m A)] at he
  exact r166Real_eq_neg_zero _ he.symm

theorem p3ad_rotation_difference (m : TreeN → Bool) (a d f g : TreeR QStar) (A : V) :
    A₊ (G m a d A) (A₋ (G m f g A)) = A₊ (Aₛ (a+ -f) (M m A)) (Aₛ (d+ -g) (K m (M m A))) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (A₊ (G m a d A) (A₋ (G m f g A))) i = c (A₊ (Aₛ (a+ -f) (M m A)) (Aₛ (d+ -g) (K m (M m A)))) i
  unfold p3adRealRotation
  simp only [p3i_coeff_add,p3i_coeff_neg,p3i_coeff_scale]
  exact p3ad_difference_alg _ a d f g _ _

private theorem p3ad_scaled_orthogonal_energy (X Y : V) (a d : TreeR QStar) (h : E X Y = 𝟘) (he : E Y Y = E X X) :
    E (A₊ (Aₛ a X) (Aₛ d Y)) (A₊ (Aₛ a X) (Aₛ d Y)) = (a*a+d*d)*E X X := by
  have hs : E Y X = 𝟘 := (p3m_pair_symm o b x ρ Y X).trans h
  simp only [p3z_pair_add_left,p3h_pair_E_add_right,p3m_pair_scale_left,p3h_pair_E_scale_right,h,hs,he,mul_zero,add_zero,zero_add]
  rw [← mul_assoc,← mul_assoc,← right_distrib]

theorem p3ad_rotation_chord_exact (m : TreeN → Bool) (a d f g : TreeR QStar) (A : V) :
    δ (R (G m a d A)) (R (G m f g A)) = p3adChord a d f g * E (M m A) (M m A) := by
  unfold r73HaarSqDist omegaHaarCompletion_difference
  rw [← p3h_pair_realize_neg,← p3h_pair_realize_add,p3ad_rotation_difference,← omegaHaarCompletion_pair_self]
  change E (A₊ (Aₛ (a+ -f) (M m A)) (Aₛ (d+ -g) (K m (M m A)))) (A₊ (Aₛ (a+ -f) (M m A)) (Aₛ (d+ -g) (K m (M m A)))) = _
  exact p3ad_scaled_orthogonal_energy o b x ρ _ _ _ _ (p3ad_quarter_orthogonal o b x ρ m A) (p3ad_quarter_energy o b x ρ m (M m A))

theorem p3ad_rotation_chord_bound (m : TreeN → Bool) (a d f g : TreeR QStar) (A : V) :
    δ (R (G m a d A)) (R (G m f g A)) ≤ p3adChord a d f g * E A A := by
  rw [p3ad_rotation_chord_exact]
  exact TreeR.mul_le_mul_of_nonneg_left (p3ad_chord_nonneg a d f g) (p3j_mask_contraction o b x ρ _ A)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3adChord
#print axioms LocalStar.Rootless.p3ad_chord_nonneg
#print axioms LocalStar.Rootless.p3ad_chord_neg
#print axioms LocalStar.Rootless.p3ad_quarter_real
#print axioms LocalStar.Rootless.p3ad_rotation_half_mask
#print axioms LocalStar.Rootless.p3ad_quarter_square_mask
#print axioms LocalStar.Rootless.p3ad_quarter_energy
#print axioms LocalStar.Rootless.p3ad_quarter_orthogonal
#print axioms LocalStar.Rootless.p3ad_rotation_difference
#print axioms LocalStar.Rootless.p3ad_rotation_chord_exact
#print axioms LocalStar.Rootless.p3ad_rotation_chord_bound
