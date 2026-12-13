import Phase3_0062.LineHolonomy
import Phase3_0045.ProjectiveOrientation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "h" => p3hHermitian o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ TreeN.zero)
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))
local notation "n3" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
local notation "B₃" => p3blBargmann o b x ρ
local notation "half" => (TreeR.ofQ (eps (K := QStar) TreeN.one))

private theorem p3bl_orth01 : E (u n0) (u n1) = 𝟘 := p3au_unit_cross o b x ρ _ _ (by decide)
private theorem p3bl_orth02 : E (u n0) (u n2) = 𝟘 := p3au_unit_cross o b x ρ _ _ (by decide)
private theorem p3bl_orth03 : E (u n0) (u n3) = 𝟘 := p3au_unit_cross o b x ρ _ _ (by decide)
private theorem p3bl_orth12 : E (u n1) (u n2) = 𝟘 := p3au_unit_cross o b x ρ _ _ (by decide)
private theorem p3bl_orth13 : E (u n1) (u n3) = 𝟘 := p3au_unit_cross o b x ρ _ _ (by decide)
private theorem p3bl_orth23 : E (u n2) (u n3) = 𝟘 := p3au_unit_cross o b x ρ _ _ (by decide)
private theorem p3bl_J0 : J (u n0) = u n1 := p3i_pair_unit_J_odd o b x ρ n0
private theorem p3bl_J2 : J (u n2) = u n3 := p3i_pair_unit_J_odd o b x ρ n1

private theorem p3bl_overlap_ab (r : TreeR QStar) : h (u n0) (Aₛ r (A₊ (u n0) (u n2))) = (r,𝟘) := by
  apply Prod.ext
  · change E (u n0) (Aₛ r (A₊ (u n0) (u n2))) = r
    rw [p3h_pair_E_scale_right,p3h_pair_E_add_right,p3i_pair_unit_energy,p3bl_orth02 o b x ρ,add_zero,mul_one]
  · change E (J (u n0)) (Aₛ r (A₊ (u n0) (u n2))) = 𝟘
    rw [p3bl_J0 o b x ρ,p3h_pair_E_scale_right,p3h_pair_E_add_right,p3m_pair_symm o b x ρ (u n1) (u n0),p3bl_orth01 o b x ρ,p3bl_orth12 o b x ρ,add_zero,mul_zero]

private theorem p3bl_overlap_ac (r : TreeR QStar) : h (u n0) (Aₛ r (A₊ (u n0) (u n3))) = (r,𝟘) := by
  apply Prod.ext
  · change E (u n0) (Aₛ r (A₊ (u n0) (u n3))) = r
    rw [p3h_pair_E_scale_right,p3h_pair_E_add_right,p3i_pair_unit_energy,p3bl_orth03 o b x ρ,add_zero,mul_one]
  · change E (J (u n0)) (Aₛ r (A₊ (u n0) (u n3))) = 𝟘
    rw [p3bl_J0 o b x ρ,p3h_pair_E_scale_right,p3h_pair_E_add_right,p3m_pair_symm o b x ρ (u n1) (u n0),p3bl_orth01 o b x ρ,p3bl_orth13 o b x ρ,add_zero,mul_zero]

private theorem p3bl_overlap_bc (r : TreeR QStar) : h (Aₛ r (A₊ (u n0) (u n2))) (Aₛ r (A₊ (u n0) (u n3))) = (r*r,r*r) := by
  apply Prod.ext
  · change E (Aₛ r (A₊ (u n0) (u n2))) (Aₛ r (A₊ (u n0) (u n3))) = r*r
    rw [p3m_pair_scale_left,p3h_pair_E_scale_right,p3z_pair_add_left,p3h_pair_E_add_right,p3h_pair_E_add_right,
      p3m_pair_symm o b x ρ (u n2) (u n0)]
    simp only [p3i_pair_unit_energy,p3bl_orth02 o b x ρ,p3bl_orth03 o b x ρ,p3bl_orth23 o b x ρ,add_zero,mul_one]
  · change E (J (Aₛ r (A₊ (u n0) (u n2)))) (Aₛ r (A₊ (u n0) (u n3))) = r*r
    rw [p3h_pair_J_scale,p3h_pair_J_add,p3bl_J0 o b x ρ,p3bl_J2 o b x ρ,p3m_pair_scale_left,p3h_pair_E_scale_right,
      p3z_pair_add_left,p3h_pair_E_add_right,p3h_pair_E_add_right,
      p3m_pair_symm o b x ρ (u n1) (u n0),p3m_pair_symm o b x ρ (u n3) (u n0)]
    simp only [p3i_pair_unit_energy,p3bl_orth01 o b x ρ,p3bl_orth03 o b x ρ,p3bl_orth13 o b x ρ,add_zero,zero_add,mul_one]

theorem p3bl_frame_triangle (r : TreeR QStar) :
    B₃ (u n0) (Aₛ r (A₊ (u n0) (u n2))) (Aₛ r (A₊ (u n0) (u n3))) = (r*((r*r)*r),r*((r*r)*r)) := by
  unfold p3blBargmann
  rw [p3h_hermitian_conjugate o b x ρ (u n0) (Aₛ r (A₊ (u n0) (u n3))),p3bl_overlap_ab,p3bl_overlap_bc,p3bl_overlap_ac]
  apply Prod.ext <;> simp only [r173RotationMul,r173RotationInv,mul_zero,zero_mul,neg_zero,add_zero,zero_add]

private theorem p3bl_sqrt_half : r84C_sqrtR half*r84C_sqrtR half = half := by
  apply r84C_sqrtR_square
  rw [← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg TreeN.one)

theorem p3bl_unit_triangle_exists : ∃ A B F : V, E A A = 𝟙 ∧ E B B = 𝟙 ∧ E F F = 𝟙 ∧
    (B₃ A B F).2 ≠ 𝟘 := by
  let r := r84C_sqrtR half
  refine ⟨u n0,Aₛ r (A₊ (u n0) (u n2)),Aₛ r (A₊ (u n0) (u n3)),p3i_pair_unit_energy o b x ρ n0,?_,?_,?_⟩
  · rw [p3m_pair_scale_left,p3h_pair_E_scale_right,← mul_assoc,p3ak_orthogonal_energy_add o b x ρ _ _ (p3bl_orth02 o b x ρ),p3i_pair_unit_energy,p3i_pair_unit_energy]
    change (r*r)*(𝟙+𝟙) = 𝟙
    rw [show r*r = half from p3bl_sqrt_half,left_distrib,mul_one,r165Half_add]
  · rw [p3m_pair_scale_left,p3h_pair_E_scale_right,← mul_assoc,p3ak_orthogonal_energy_add o b x ρ _ _ (p3bl_orth03 o b x ρ),p3i_pair_unit_energy,p3i_pair_unit_energy]
    change (r*r)*(𝟙+𝟙) = 𝟙
    rw [show r*r = half from p3bl_sqrt_half,left_distrib,mul_one,r165Half_add]
  · rw [p3bl_frame_triangle]
    change r*((r*r)*r) ≠ 𝟘
    rw [mul_left_comm r (r*r) r,show r*r = half from p3bl_sqrt_half]
    intro hz
    have hh := (omegaReal_square_eq_zero_iff half).1 hz
    have ht := r165Two_half
    rw [hh,mul_zero] at ht
    exact TreeR.zero_ne_one ht

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bl_frame_triangle
#print axioms LocalStar.Rootless.p3bl_unit_triangle_exists
