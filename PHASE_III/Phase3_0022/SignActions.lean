import Phase3_0021.SignedClassification
import Phase3_0009.PairDynamics
import Phase3_0012.Compression
import Rootless_Global.G598HaarHalfAnglePlane

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3v_sign_sq_mul (s : Bool) (a : TreeR QStar) :
    (p3iSign s*a)*(p3iSign s*a) = a*a := by
  cases s with
  | false =>
    change ((-𝟙 : TreeR QStar)*a)*((-𝟙 : TreeR QStar)*a) = _
    have h : (-𝟙 : TreeR QStar)*a = -a := by rw [neg_mul,one_mul]
    rw [h,neg_mul_neg]
  | true => change (𝟙*a)*(𝟙*a) = _; simp only [one_mul]

private theorem p3v_sign_twice (s : Bool) (a : TreeR QStar) : p3iSign s*(p3iSign s*a) = a := by
  cases s with
  | false =>
    change (-𝟙 : TreeR QStar)*((-𝟙 : TreeR QStar)*a) = _
    have h : (-𝟙 : TreeR QStar)*a = -a := by rw [neg_mul,one_mul]
    rw [h,neg_mul,one_mul,neg_neg]
  | true => change (𝟙 : TreeR QStar)*(𝟙*a) = _; simp only [one_mul]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "M" => p3iPairMask o b x ρ

def p3vDiagonal (s : TreeN → Bool) (A : V) : V := A₊ (Aₛ omegaRealTwo (M s A)) (A₋ A)

local notation "D" => p3vDiagonal o b x ρ

theorem p3v_diagonal_coeff (s : TreeN → Bool) (A : V) (i : TreeN) : c (D s A) i = p3iSign (s i)*c A i := by
  unfold p3vDiagonal
  rw [p3i_coeff_add,p3i_coeff_scale,p3i_coeff_neg,p3i_pair_mask_coeff]
  cases s i with
  | false => change omegaRealTwo * 𝟘 + -c A i = -𝟙 * c A i; rw [mul_zero,zero_add,neg_mul,one_mul]
  | true => change omegaRealTwo * c A i + -c A i = 𝟙 * c A i; rw [omegaRealTwo_mul_eq_add,one_mul,add_assoc,add_neg_cancel,add_zero]

theorem p3v_diagonal_involution (s : TreeN → Bool) (A : V) : D s (D s A) = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (D s A)) i = c A i
  rw [p3v_diagonal_coeff,p3v_diagonal_coeff,p3v_sign_twice]

theorem p3v_diagonal_add (s : TreeN → Bool) (A B : V) : D s (A₊ A B) = A₊ (D s A) (D s B) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (A₊ A B)) i = c (A₊ (D s A) (D s B)) i
  rw [p3v_diagonal_coeff,p3i_coeff_add,p3i_coeff_add,p3v_diagonal_coeff,p3v_diagonal_coeff,left_distrib]

theorem p3v_diagonal_scale (s : TreeN → Bool) (a : TreeR QStar) (A : V) : D s (Aₛ a A) = Aₛ a (D s A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (Aₛ a A)) i = c (Aₛ a (D s A)) i
  rw [p3v_diagonal_coeff,p3i_coeff_scale,p3i_coeff_scale,p3v_diagonal_coeff,mul_left_comm]

theorem p3v_diagonal_energy (s : TreeN → Bool) (A : V) : E (D s A) (D s A) = E A A := by
  apply p3t_energy_of_pair_squares o b x ρ
  intro n
  rw [p3v_diagonal_coeff,p3v_diagonal_coeff,p3v_sign_sq_mul,p3v_sign_sq_mul]

private theorem p3v_energy_expand (A B : V) : E (A₊ A B) (A₊ A B) = (E A A + omegaRealTwo*E A B) + E B B := by
  unfold p3hPairE
  rw [p3h_pair_realize_add,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_comm o (R B) (R A),omegaRealTwo_mul_eq_add]
  simp only [add_assoc]

theorem p3v_diagonal_pair (s : TreeN → Bool) (A B : V) : E (D s A) (D s B) = E A B := by
  have h := p3v_diagonal_energy o b x ρ s (A₊ A B)
  rw [p3v_diagonal_add,p3v_energy_expand,p3v_energy_expand,p3v_diagonal_energy,p3v_diagonal_energy] at h
  have he : omegaRealTwo*E (D s A) (D s B) = omegaRealTwo*E A B := CRing.add_left_cancel (CRing.add_right_cancel h)
  have hf := congrArg (fun z : TreeR QStar => TreeR.ofQ (eps (K := QStar) TreeN.one)*z) he
  try dsimp only at hf
  simp only [← mul_assoc,r165Half_two,one_mul] at hf
  exact hf

theorem p3v_diagonal_adjoint (s : TreeN → Bool) (A B : V) : E (D s A) B = E A (D s B) := by
  calc
    _ = E (D s A) (D s (D s B)) := congrArg (E (D s A)) (p3v_diagonal_involution o b x ρ s B).symm
    _ = _ := p3v_diagonal_pair o b x ρ s A (D s B)

end

def p3vOddMask (σ : TreeN → Bool) (i : TreeN) : Bool := if (p3gPairAddress i).2 then σ (p3gPairAddress i).1 else true

theorem p3v_odd_mask_even (σ : TreeN → Bool) (n : TreeN) : p3vOddMask σ (p3gTwice n) = true := by
  unfold p3vOddMask
  rw [p3g_address_even] <;> rfl

theorem p3v_odd_mask_odd (σ : TreeN → Bool) (n : TreeN) : p3vOddMask σ (TreeN.succ (p3gTwice n)) = σ n := by
  unfold p3vOddMask
  rw [p3g_address_odd] <;> rfl

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "D" => p3vDiagonal o b x ρ

def p3vSignedJ (σ : TreeN → Bool) (A : V) : V := D (p3vOddMask σ) (J (D (p3vOddMask σ) A))

local notation "T" => p3vSignedJ o b x ρ

theorem p3v_signed_coeff_even (σ : TreeN → Bool) (A : V) (n : TreeN) :
    c (T σ A) (ev n) = -(p3iSign (σ n)*c A (TreeN.succ (ev n))) := by
  unfold p3vSignedJ
  rw [p3v_diagonal_coeff,p3i_pair_J_even,p3v_diagonal_coeff,p3v_odd_mask_even,p3v_odd_mask_odd]
  change (𝟙 : TreeR QStar)*_ = _
  rw [one_mul]

theorem p3v_signed_coeff_odd (σ : TreeN → Bool) (A : V) (n : TreeN) :
    c (T σ A) (TreeN.succ (ev n)) = p3iSign (σ n)*c A (ev n) := by
  unfold p3vSignedJ
  rw [p3v_diagonal_coeff,p3i_pair_J_odd,p3v_diagonal_coeff,p3v_odd_mask_odd,p3v_odd_mask_even]
  change p3iSign (σ n)*(𝟙*c A (ev n)) = _
  rw [one_mul]

theorem p3v_signed_pair (σ : TreeN → Bool) (A B : V) : E (T σ A) (T σ B) = E A B := by
  unfold p3vSignedJ
  rw [p3v_diagonal_pair,p3h_pair_J_isometry,p3v_diagonal_pair]

theorem p3v_signed_skew (σ : TreeN → Bool) (A B : V) : E (T σ A) B = -E A (T σ B) := by
  unfold p3vSignedJ
  rw [p3v_diagonal_adjoint o b x ρ _ (J (D (p3vOddMask σ) A)) B,p3h_pair_J_skew,
    p3v_diagonal_adjoint o b x ρ _ A (J (D (p3vOddMask σ) B))]

theorem p3v_signed_add (σ : TreeN → Bool) (A B : V) : T σ (A₊ A B) = A₊ (T σ A) (T σ B) := by
  unfold p3vSignedJ
  rw [p3v_diagonal_add,p3h_pair_J_add,p3v_diagonal_add]

theorem p3v_signed_scale (σ : TreeN → Bool) (a : TreeR QStar) (A : V) : T σ (Aₛ a A) = Aₛ a (T σ A) := by
  unfold p3vSignedJ
  rw [p3v_diagonal_scale,p3h_pair_J_scale,p3v_diagonal_scale]

theorem p3v_signed_coeff_square (σ : TreeN → Bool) (A : V) (i : TreeN) :
    c (T σ A) i*c (T σ A) i = c (J A) i*c (J A) i := by
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3v_signed_coeff_even,p3i_pair_J_even,neg_mul_neg,neg_mul_neg,p3v_sign_sq_mul]
  · rw [p3v_signed_coeff_odd,p3i_pair_J_odd,p3v_sign_sq_mul]

theorem p3v_signed_transfer (σ : TreeN → Bool) (i j : TreeN) : p3pTransfer o b x ρ (T σ) i j = p3pTransfer o b x ρ J i j :=
  p3v_signed_coeff_square o b x ρ σ (u i) j

theorem p3v_signed_cofinal (σ : TreeN → Bool) : p3tCofinalOptimal o b x ρ (T σ) :=
  (p3t_cofinal_iff_transfers o b x ρ (T σ) (p3v_signed_skew o b x ρ σ)
    (fun A => by rw [p3v_signed_pair]; exact TreeR.le_refl _)).2 (p3v_signed_transfer o b x ρ σ)

theorem p3v_signed_square (σ : TreeN → Bool) (A : V) : T σ (T σ A) = A₋ A :=
  p3u_cofinal_square o b x ρ (T σ) (p3v_signed_skew o b x ρ σ)
    (fun B => by rw [p3v_signed_pair]; exact TreeR.le_refl _) (p3v_signed_cofinal o b x ρ σ) A

theorem p3v_signed_read (σ : TreeN → Bool) (n : TreeN) : p3uBlockSign o b x ρ (T σ) n = p3iSign (σ n) := by
  unfold p3uBlockSign
  rw [p3v_signed_coeff_odd,p3k_unit_coefficient_self,mul_one]

theorem p3v_signed_classification (T' : V → V) (hs : ∀ A B, E (T' A) B = -E A (T' B))
    (hi : ∀ A, E (T' A) (T' A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T')
    (σ : TreeN → Bool) (hσ : ∀ n, p3uBlockSign o b x ρ T' n = p3iSign (σ n)) (A : V) : T' A = T σ A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T' A) i = c (T σ A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3u_cofinal_coeff_even o b x ρ T' hs hi ho,p3v_signed_coeff_even,hσ]
  · rw [p3u_cofinal_coeff_odd o b x ρ T' hs hi ho,p3v_signed_coeff_odd,hσ]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3vDiagonal
#print axioms LocalStar.Rootless.p3v_diagonal_coeff
#print axioms LocalStar.Rootless.p3v_diagonal_involution
#print axioms LocalStar.Rootless.p3v_diagonal_add
#print axioms LocalStar.Rootless.p3v_diagonal_scale
#print axioms LocalStar.Rootless.p3v_diagonal_energy
#print axioms LocalStar.Rootless.p3v_diagonal_pair
#print axioms LocalStar.Rootless.p3v_diagonal_adjoint
#print axioms LocalStar.Rootless.p3vOddMask
#print axioms LocalStar.Rootless.p3v_odd_mask_even
#print axioms LocalStar.Rootless.p3v_odd_mask_odd
#print axioms LocalStar.Rootless.p3vSignedJ
#print axioms LocalStar.Rootless.p3v_signed_coeff_even
#print axioms LocalStar.Rootless.p3v_signed_coeff_odd
#print axioms LocalStar.Rootless.p3v_signed_pair
#print axioms LocalStar.Rootless.p3v_signed_skew
#print axioms LocalStar.Rootless.p3v_signed_add
#print axioms LocalStar.Rootless.p3v_signed_scale
#print axioms LocalStar.Rootless.p3v_signed_coeff_square
#print axioms LocalStar.Rootless.p3v_signed_transfer
#print axioms LocalStar.Rootless.p3v_signed_cofinal
#print axioms LocalStar.Rootless.p3v_signed_square
#print axioms LocalStar.Rootless.p3v_signed_read
#print axioms LocalStar.Rootless.p3v_signed_classification
