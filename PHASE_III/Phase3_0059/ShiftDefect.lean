import Phase3_0058.AmbientShift
import Phase3_0036.OrbitGeometry
import Phase3_0011.MatrixUnits

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3biHeadMask : TreeN → Bool
  | [] => true
  | _::[] => true
  | _::_::_ => false

theorem p3bi_head_even_succ (n : TreeN) : p3biHeadMask (p3gTwice (TreeN.succ n)) = false := rfl

theorem p3bi_head_odd_succ (n : TreeN) : p3biHeadMask (TreeN.succ (p3gTwice (TreeN.succ n))) = false := rfl

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "T" => p3bhPairShift o b x ρ
local notation "S" => p3bhPairBack o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "D" => (M p3biHeadMask)
local notation "F" => (M (fun i => !(p3biHeadMask i)))
local notation "A₊" => p3hPairAdd o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "Z" => p3hPairZero o b x ρ

theorem p3bi_back_even (A : V) (n : TreeN) : c (S A) (p3gTwice n) = c A (p3gTwice (TreeN.succ n)) := by
  induction A using Quotient.ind with
  | _ B =>
    change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (p3gTwice n)) (p3gBlockLimit o b x ρ (p3bhBackBlock B)) =
      omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (p3gTwice (TreeN.succ n))) (p3gBlockLimit o b x ρ B)
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient,p3g_stream_even,p3g_stream_even] <;> rfl

theorem p3bi_back_odd (A : V) (n : TreeN) : c (S A) (TreeN.succ (p3gTwice n)) = c A (TreeN.succ (p3gTwice (TreeN.succ n))) := by
  induction A using Quotient.ind with
  | _ B =>
    change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (TreeN.succ (p3gTwice n))) (p3gBlockLimit o b x ρ (p3bhBackBlock B)) =
      omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (TreeN.succ (p3gTwice (TreeN.succ n)))) (p3gBlockLimit o b x ρ B)
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient,p3g_stream_odd,p3g_stream_odd] <;> rfl

theorem p3bi_shift_J (A : V) : T (J A) = J (T A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T (J A)) i = c (J (T A)) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3i_pair_J_even]
    cases n with
    | nil =>
      change c (T (J A)) TreeN.zero = -c (T A) TreeN.one
      rw [p3bh_shift_zero,p3bh_shift_one,neg_zero]
    | cons u n =>
      cases u
      change c (T (J A)) (p3gTwice (TreeN.succ n)) = -c (T A) (TreeN.succ (p3gTwice (TreeN.succ n)))
      rw [p3bh_shift_even,p3bh_shift_odd,p3i_pair_J_even]
  · rw [p3i_pair_J_odd]
    cases n with
    | nil =>
      change c (T (J A)) TreeN.one = c (T A) TreeN.zero
      rw [p3bh_shift_one,p3bh_shift_zero]
    | cons u n =>
      cases u
      change c (T (J A)) (TreeN.succ (p3gTwice (TreeN.succ n))) = c (T A) (p3gTwice (TreeN.succ n))
      rw [p3bh_shift_odd,p3bh_shift_even,p3i_pair_J_odd]

theorem p3bi_back_J (A : V) : S (J A) = J (S A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (S (J A)) i = c (J (S A)) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3bi_back_even,p3i_pair_J_even,p3i_pair_J_even,p3bi_back_odd]
  · rw [p3bi_back_odd,p3i_pair_J_odd,p3i_pair_J_odd,p3bi_back_even]

theorem p3bi_shift_back_mask (A : V) : T (S A) = F A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T (S A)) i = c (F A) i
  rw [p3i_pair_mask_coeff]
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (T (S A)) TreeN.zero = 𝟘
      exact p3bh_shift_zero o b x ρ _
    | cons u n =>
      cases u
      change c (T (S A)) (p3gTwice (TreeN.succ n)) = c A (p3gTwice (TreeN.succ n))
      rw [p3bh_shift_even,p3bi_back_even]
  · cases n with
    | nil =>
      change c (T (S A)) TreeN.one = 𝟘
      exact p3bh_shift_one o b x ρ _
    | cons u n =>
      cases u
      change c (T (S A)) (TreeN.succ (p3gTwice (TreeN.succ n))) = c A (TreeN.succ (p3gTwice (TreeN.succ n)))
      rw [p3bh_shift_odd,p3bi_back_odd]

theorem p3bi_defect_split (A : V) : A₊ (D A) (T (S A)) = A := by
  rw [p3bi_shift_back_mask]
  exact p3j_mask_complement o b x ρ p3biHeadMask A

theorem p3bi_defect_orthogonal (A B : V) : E (D A) (T B) = 𝟘 := by
  have h : T B = F (T B) := by
    rw [← p3bi_shift_back_mask,p3bh_back_shift]
  rw [h]
  apply p3ak_disjoint_masks_orthogonal
  intro i hi
  cases hs : p3biHeadMask i with
  | false => rfl
  | true => rw [hs] at hi; cases hi

theorem p3bi_shift_adjoint (A B : V) : E (T A) B = E A (S B) := by
  calc
    E (T A) B = E (T A) (A₊ (D B) (T (S B))) := congrArg (E (T A)) (p3bi_defect_split o b x ρ B).symm
    _ = E (T A) (D B) + E (T A) (T (S B)) := p3h_pair_E_add_right o b x ρ _ _ _
    _ = E A (S B) := by
      rw [p3m_pair_symm o b x ρ (T A) (D B),p3bi_defect_orthogonal,zero_add]
      exact p3bh_shift_pair o b x ρ A (S B)

theorem p3bi_image_iff (A : V) : (∃ B : V, T B = A) ↔ c A TreeN.zero = 𝟘 ∧ c A TreeN.one = 𝟘 := by
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨p3bh_shift_zero o b x ρ B,p3bh_shift_one o b x ρ B⟩
  · rintro ⟨h0,h1⟩
    refine ⟨S A,?_⟩
    rw [p3bi_shift_back_mask]
    apply p3h_pair_coefficient_ext o b x ρ
    intro i
    change c (F A) i = c A i
    rw [p3i_pair_mask_coeff]
    cases i with
    | nil => exact h0.symm
    | cons u n =>
      cases u
      cases n with
      | nil => exact h1.symm
      | cons v n => rfl

theorem p3bi_defect_J (A : V) : D (J A) = J (D A) := by
  symm
  apply p3i_mask_commutes_J
  intro n
  cases n with
  | nil => rfl
  | cons u n => cases u; rfl

theorem p3bi_defect_idem (A : V) : D (D A) = D A := p3j_mask_idempotent o b x ρ p3biHeadMask A

theorem p3bi_defect_energy (A : V) : E A A = E (D A) (D A) + E (S A) (S A) := by
  calc
    E A A = E (A₊ (D A) (T (S A))) (A₊ (D A) (T (S A))) := by rw [p3bi_defect_split]
    _ = E (D A) (D A) + E (T (S A)) (T (S A)) := p3ak_orthogonal_energy_add o b x ρ _ _ (p3bi_defect_orthogonal o b x ρ A (S A))
    _ = _ := by rw [show E (T (S A)) (T (S A)) = E (S A) (S A) from p3bh_shift_pair o b x ρ _ _]

theorem p3bi_unit_coeff_distinct (i j : TreeN) (h : i ≠ j) : c (p3iPairUnit o b x ρ j) i = 𝟘 := by
  unfold p3iPairCoefficient
  rw [p3i_pair_unit_realize]
  exact p3f_unit_increment_pair_distinct o b (x::ρ) i j h

theorem p3bi_defect_coordinates (A : V) : D A = A₊
    (p3hPairScale o b x ρ (c A TreeN.zero) (p3iPairUnit o b x ρ TreeN.zero))
    (p3hPairScale o b x ρ (c A TreeN.one) (p3iPairUnit o b x ρ TreeN.one)) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D A) i = c (A₊ _ _) i
  rw [p3i_pair_mask_coeff,p3i_coeff_add,p3i_coeff_scale,p3i_coeff_scale]
  cases i with
  | nil =>
    change c A TreeN.zero = c A TreeN.zero*c (p3iPairUnit o b x ρ TreeN.zero) TreeN.zero + c A TreeN.one*c (p3iPairUnit o b x ρ TreeN.one) TreeN.zero
    rw [p3k_unit_coefficient_self,p3bi_unit_coeff_distinct o b x ρ TreeN.zero TreeN.one (by intro h; cases h),mul_one,mul_zero,add_zero]
  | cons u n =>
    cases u
    cases n with
    | nil =>
      change c A TreeN.one = c A TreeN.zero*c (p3iPairUnit o b x ρ TreeN.zero) TreeN.one + c A TreeN.one*c (p3iPairUnit o b x ρ TreeN.one) TreeN.one
      rw [p3bi_unit_coeff_distinct o b x ρ TreeN.one TreeN.zero (by intro h; cases h),p3k_unit_coefficient_self,mul_zero,mul_one,zero_add]
    | cons v n =>
      cases v
      change (𝟘 : TreeR QStar) = c A TreeN.zero*c (p3iPairUnit o b x ρ TreeN.zero) (TreeN.succ (TreeN.succ n)) + c A TreeN.one*c (p3iPairUnit o b x ρ TreeN.one) (TreeN.succ (TreeN.succ n))
      rw [p3bi_unit_coeff_distinct o b x ρ _ TreeN.zero (by intro h; cases h),p3bi_unit_coeff_distinct o b x ρ _ TreeN.one (by intro h; cases h),mul_zero,mul_zero,zero_add]

theorem p3bi_back_kernel_iff (A : V) : S A = Z ↔ D A = A := by
  constructor
  · intro h
    have hs := p3bi_defect_split o b x ρ A
    rw [h,p3bh_pair_shift_zero_vector,p3h_pair_add_zero] at hs
    exact hs
  · intro h
    have hz : F A = Z := by
      apply p3h_pair_coefficient_ext o b x ρ
      intro i
      change c (F A) i = c Z i
      have hc := congrArg (fun B => c B i) h
      rw [p3i_pair_mask_coeff] at hc
      rw [p3i_pair_mask_coeff]
      have hzero : c Z i = 𝟘 := by
        unfold p3iPairCoefficient
        rw [p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_right]
      rw [hzero]
      cases hi : p3biHeadMask i with
      | false => rw [hi] at hc; exact hc.symm
      | true => rfl
    have he : T (S A) = T Z := by
      rw [p3bi_shift_back_mask,hz,p3bh_pair_shift_zero_vector]
    have hh := congrArg S he
    rw [p3bh_back_shift,p3bh_back_shift] at hh
    exact hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3biHeadMask
#print axioms LocalStar.Rootless.p3bi_head_even_succ
#print axioms LocalStar.Rootless.p3bi_head_odd_succ
#print axioms LocalStar.Rootless.p3bi_back_even
#print axioms LocalStar.Rootless.p3bi_back_odd
#print axioms LocalStar.Rootless.p3bi_shift_J
#print axioms LocalStar.Rootless.p3bi_back_J
#print axioms LocalStar.Rootless.p3bi_shift_back_mask
#print axioms LocalStar.Rootless.p3bi_defect_split
#print axioms LocalStar.Rootless.p3bi_defect_orthogonal
#print axioms LocalStar.Rootless.p3bi_shift_adjoint
#print axioms LocalStar.Rootless.p3bi_image_iff
#print axioms LocalStar.Rootless.p3bi_defect_J
#print axioms LocalStar.Rootless.p3bi_defect_idem
#print axioms LocalStar.Rootless.p3bi_defect_energy
#print axioms LocalStar.Rootless.p3bi_unit_coeff_distinct
#print axioms LocalStar.Rootless.p3bi_defect_coordinates
#print axioms LocalStar.Rootless.p3bi_back_kernel_iff
