import Phase3_0044.ProjectiveDistance
import Phase3_0022.SignedResponse
import Phase3_0031.CrossWitness

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "F" => (fun σ => p3vDiagonal o b x ρ (p3vOddMask σ))
local notation "D" => p3atLineDistance o b x ρ
local notation "h" => p3hHermitian o b x ρ
local notation "C" => p3hPairComplexScale o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice
local notation "od" => (fun i => TreeN.succ (ev i))

def p3auSignedHermitian (σ : TreeN → Bool) (A B : V) : r173RotationCoord := (E A B,E (T σ A) B)

theorem p3au_signed_hermitian_transport (σ : TreeN → Bool) (A B : V) :
    p3auSignedHermitian o b x ρ σ A B = h (F σ A) (F σ B) := by
  apply Prod.ext
  · change E A B = E (F σ A) (F σ B)
    exact (p3v_diagonal_pair o b x ρ (p3vOddMask σ) A B).symm
  · change E (F σ (J (F σ A))) B = E (J (F σ A)) (F σ B)
    exact p3v_diagonal_adjoint o b x ρ (p3vOddMask σ) _ _

def p3auSignedScale (σ : TreeN → Bool) (z : r173RotationCoord) (A : V) : V := A₊ (Aₛ z.1 A) (Aₛ z.2 (T σ A))

theorem p3au_signed_scale_transport (σ : TreeN → Bool) (z : r173RotationCoord) (A : V) :
    F σ (p3auSignedScale o b x ρ σ z A) = C z (F σ A) := by
  unfold p3auSignedScale p3hPairComplexScale
  dsimp only; rw [p3v_diagonal_add,p3v_diagonal_scale,p3v_diagonal_scale]
  change A₊ (Aₛ z.1 (F σ A)) (Aₛ z.2 (F σ (F σ (J (F σ A))))) = _
  dsimp only; rw [p3v_diagonal_involution]

def p3auSignedDistance (σ : TreeN → Bool) (A B : V) : TreeR QStar := D (F σ A) (F σ B)

local notation "DS" => p3auSignedDistance o b x ρ
local notation "HS" => p3auSignedHermitian o b x ρ

theorem p3au_signed_distance_square (σ : TreeN → Bool) (A B : V) (hu : E A A = 𝟙) :
    r173RotationNorm (HS σ A B)+DS σ A B*DS σ A B = E B B := by
  have ha : E (F σ A) (F σ A) = 𝟙 := (p3v_diagonal_energy o b x ρ (p3vOddMask σ) A).trans hu
  have ht := p3at_line_distance_square o b x ρ (F σ A) (F σ B) ha
  rw [← p3au_signed_hermitian_transport,p3v_diagonal_energy] at ht
  exact ht

theorem p3au_signed_distance_triangle (σ : TreeN → Bool) (A B G : V)
    (ha : E A A = 𝟙) (hb : E B B = 𝟙) (hg : E G G = 𝟙) : DS σ A G ≤ DS σ A B+DS σ B G :=
  p3at_line_distance_triangle o b x ρ (F σ A) (F σ B) (F σ G)
    ((p3v_diagonal_energy o b x ρ _ A).trans ha) ((p3v_diagonal_energy o b x ρ _ B).trans hb) ((p3v_diagonal_energy o b x ρ _ G).trans hg)

theorem p3au_signed_zero_iff (σ : TreeN → Bool) (A B : V) (ha : E A A = 𝟙) (hb : E B B = 𝟙) :
    DS σ A B = 𝟘 ↔ ∃ z : r173RotationCoord, r173RotationUnit z ∧ B = p3auSignedScale o b x ρ σ z A := by
  have ht := p3at_line_distance_zero_iff o b x ρ (F σ A) (F σ B)
    ((p3v_diagonal_energy o b x ρ _ A).trans ha) ((p3v_diagonal_energy o b x ρ _ B).trans hb)
  constructor
  · intro hd
    obtain ⟨z,hz,he⟩ := ht.1 hd
    rw [← p3au_signed_scale_transport] at he
    have hf := congrArg (F σ) he
    dsimp only at hf; rw [p3v_diagonal_involution,p3v_diagonal_involution] at hf
    exact ⟨z,hz,hf⟩
  · intro hd
    obtain ⟨z,hz,he⟩ := hd
    apply ht.2
    exact ⟨z,hz,(congrArg (F σ) he).trans (p3au_signed_scale_transport o b x ρ σ z A)⟩

theorem p3au_signed_distance_transport (σ : TreeN → Bool) (A B : V) :
    DS σ (F σ A) (F σ B) = D A B := by
  unfold p3auSignedDistance
  dsimp only; rw [p3v_diagonal_involution,p3v_diagonal_involution]

theorem p3au_uniform_norm (s : Bool) (A B : V) : r173RotationNorm (HS (fun _ => s) A B) = r173RotationNorm (h A B) := by
  cases s
  · change E A B*E A B+E (T (fun _ => false) A) B*E (T (fun _ => false) A) B = _
    rw [p3v_signed_all_false,p3m_pair_symm o b x ρ (A₋ (J A)) B,p3z_pair_neg_right,neg_mul_neg,p3m_pair_symm o b x ρ B (J A)] <;> rfl
  · change E A B*E A B+E (T (fun _ => true) A) B*E (T (fun _ => true) A) B = _
    rw [p3v_signed_all_true] <;> rfl

theorem p3au_uniform_distance (s : Bool) (A B : V) (ha : E A A = 𝟙) : DS (fun _ => s) A B = D A B := by
  have h1 := p3au_signed_distance_square o b x ρ (fun _ => s) A B ha
  rw [p3au_uniform_norm] at h1
  have he := CRing.add_left_cancel (h1.trans (p3at_line_distance_square o b x ρ A B ha).symm)
  have hn : 𝟘 ≤ DS (fun _ => s) A B := p3at_line_distance_nonneg o b x ρ _ _
  exact r83C_nonneg_square_root_unique _ _ hn (p3at_line_distance_nonneg o b x ρ A B) he

theorem p3au_unit_cross (i j : TreeN) (hij : i ≠ j) : E (u i) (u j) = 𝟘 := by
  rw [← p3m_coeff_pair]
  exact p3j_unit_offdiag o b x ρ i j hij

theorem p3au_odd_injective : Function.Injective od := by
  intro i j he
  have hh := congrArg (fun k => (p3gPairAddress k).1) he
  change (p3gPairAddress (od i)).1 = (p3gPairAddress (od j)).1 at hh
  rw [p3g_address_odd,p3g_address_odd] at hh
  exact hh

def p3auBalancedPair (i j : TreeN) : V := Aₛ (r84C_sqrtR (ofQ (eps (K := QStar) TreeN.one))) (A₊ (u (ev i)) (u (ev j)))

local notation "M" => p3auBalancedPair o b x ρ

private theorem p3au_half_square : r84C_sqrtR (ofQ (eps (K := QStar) TreeN.one))*r84C_sqrtR (ofQ (eps (K := QStar) TreeN.one)) = ofQ (eps (K := QStar) TreeN.one) := by
  apply r84C_sqrtR_square
  rw [← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg TreeN.one)

theorem p3au_balanced_unit (i j : TreeN) (hij : i ≠ j) : E (M i j) (M i j) = 𝟙 := by
  unfold p3auBalancedPair
  rw [p3m_pair_scale_left,p3h_pair_E_scale_right,← mul_assoc,p3au_half_square,
    p3ak_orthogonal_energy_add o b x ρ _ _ (p3au_unit_cross o b x ρ _ _ (fun e => hij (p3ae_even_injective e))),
    p3i_pair_unit_energy,p3i_pair_unit_energy,left_distrib,mul_one,r165Half_add]

theorem p3au_signed_cross (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) : E (T σ (M i j)) (J (M i j)) = 𝟘 := by
  have hij : i ≠ j := fun e => hs (congrArg σ e)
  have h1 := p3au_unit_cross o b x ρ (od i) (od j) (fun e => hij (p3au_odd_injective e))
  have h2 := p3au_unit_cross o b x ρ (od j) (od i) (fun e => hij (p3au_odd_injective e).symm)
  unfold p3auBalancedPair
  rw [p3v_signed_scale,p3h_pair_J_scale,p3m_pair_scale_left,p3h_pair_E_scale_right,
    p3v_signed_add,p3h_pair_J_add,p3v_signed_forward,p3v_signed_forward,p3i_pair_unit_J_odd,p3i_pair_unit_J_odd]
  simp only [p3z_pair_add_left,p3h_pair_E_add_right,p3m_pair_scale_left,h1,h2,p3i_pair_unit_energy,mul_zero,mul_one,add_zero,zero_add]
  have hz : p3iSign (σ i)+p3iSign (σ j) = (𝟘 : TreeR QStar) := by
    generalize σ i = s at hs ⊢
    generalize σ j = t at hs ⊢
    cases s <;> cases t
    · exact False.elim (hs rfl)
    · change -𝟙+𝟙=𝟘; rw [neg_add_cancel]
    · change 𝟙+ -𝟙=𝟘; rw [add_neg_cancel]
    · exact False.elim (hs rfl)
  rw [hz,mul_zero,mul_zero]

theorem p3au_mixed_witness (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) :
    D (M i j) (J (M i j)) = 𝟘 ∧ DS σ (M i j) (J (M i j)) = 𝟙 := by
  let A := M i j
  have ha : E A A = 𝟙 := p3au_balanced_unit o b x ρ i j (fun e => hs (congrArg σ e))
  have hb : E (J A) (J A) = 𝟙 := (p3h_pair_J_isometry o b x ρ A A).trans ha
  have hz : E A (J A) = 𝟘 := by
    apply r166Real_eq_neg_zero
    calc
      E A (J A) = E (J A) A := p3m_pair_symm o b x ρ A (J A)
      _ = -E A (J A) := p3h_pair_J_skew o b x ρ A A
  have hn : HS σ A (J A) = (𝟘,𝟘) := Prod.ext hz (p3au_signed_cross o b x ρ σ i j hs)
  have ht := p3au_signed_distance_square o b x ρ σ A (J A) ha
  rw [hn,hb] at ht
  change (𝟘:TreeR QStar)*𝟘+𝟘*𝟘+DS σ A (J A)*DS σ A (J A)=𝟙 at ht
  simp only [zero_mul,zero_add] at ht
  constructor
  · apply (p3at_line_distance_zero_iff o b x ρ A (J A) ha hb).2
    refine ⟨(𝟘,𝟙),?_,?_⟩
    · change (𝟘:TreeR QStar)*𝟘+𝟙*𝟙=𝟙; rw [zero_mul,zero_add,mul_one]
    · exact (p3i_complex_action_i o b x ρ A).symm
  · apply r83C_nonneg_square_root_unique _ _ (p3at_line_distance_nonneg o b x ρ _ _) (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
    rw [one_mul]; exact ht

theorem p3au_fixed_data_iff (σ : TreeN → Bool) :
    (∀ A B : V, E A A = 𝟙 → E B B = 𝟙 → DS σ A B = D A B) ↔ ∀ i, σ i = σ TreeN.zero := by
  constructor
  · intro H i
    by_cases he : σ i = σ TreeN.zero
    · exact he
    · have hm := p3au_mixed_witness o b x ρ σ i TreeN.zero he
      have ha := p3au_balanced_unit o b x ρ i TreeN.zero (fun e => he (congrArg σ e))
      have hb := (p3h_pair_J_isometry o b x ρ (M i TreeN.zero) (M i TreeN.zero)).trans ha
      have hf := H (M i TreeN.zero) (J (M i TreeN.zero)) ha hb
      rw [hm.1,hm.2] at hf
      exact False.elim (TreeR.zero_ne_one hf.symm)
  · intro H A B ha _
    have he : σ = fun _ => σ TreeN.zero := funext H
    rw [he]
    exact p3au_uniform_distance o b x ρ _ A B ha

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3auSignedHermitian
#print axioms LocalStar.Rootless.p3au_signed_hermitian_transport
#print axioms LocalStar.Rootless.p3auSignedScale
#print axioms LocalStar.Rootless.p3au_signed_scale_transport
#print axioms LocalStar.Rootless.p3auSignedDistance
#print axioms LocalStar.Rootless.p3au_signed_distance_square
#print axioms LocalStar.Rootless.p3au_signed_distance_triangle
#print axioms LocalStar.Rootless.p3au_signed_zero_iff
#print axioms LocalStar.Rootless.p3au_signed_distance_transport
#print axioms LocalStar.Rootless.p3au_uniform_norm
#print axioms LocalStar.Rootless.p3au_uniform_distance
#print axioms LocalStar.Rootless.p3au_unit_cross
#print axioms LocalStar.Rootless.p3au_odd_injective
#print axioms LocalStar.Rootless.p3auBalancedPair
#print axioms LocalStar.Rootless.p3au_balanced_unit
#print axioms LocalStar.Rootless.p3au_signed_cross
#print axioms LocalStar.Rootless.p3au_mixed_witness
#print axioms LocalStar.Rootless.p3au_fixed_data_iff
