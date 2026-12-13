import Phase3_0059.ShiftDefect
import Phase3_0022.SignedResponse

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "T" => p3bhPairShift o b x ρ
local notation "B" => p3bhPairBack o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "ad" => p3hPairAdd o b x ρ
local notation "ng" => p3hPairNeg o b x ρ
local notation "ev" => p3gTwice
local notation "od" => (fun n => TreeN.succ (ev n))
local notation "odd" => (fun i : TreeN => Prod.snd (p3gPairAddress i))
local notation "even" => (fun i : TreeN => !(Prod.snd (p3gPairAddress i)))
local notation "u" => p3iPairUnit o b x ρ

def p3bsSingleShift (A : V) : V := ad (M odd (J A)) (T (M even (ng (J A))))

def p3bsSingleBack (A : V) : V := ad (M even (ng (J A))) (M odd (J (B A)))

local notation "F" => p3bsSingleShift o b x ρ
local notation "G" => p3bsSingleBack o b x ρ

theorem p3bs_single_shift_zero (A : V) : c (F A) TreeN.zero = 𝟘 := by
  unfold p3bsSingleShift
  rw [p3i_coeff_add,p3i_pair_mask_coeff,p3bh_shift_zero]
  change (𝟘 : TreeR QStar) + 𝟘 = 𝟘
  exact zero_add _

theorem p3bs_single_shift_odd (A : V) (n : TreeN) : c (F A) (od n) = c A (ev n) := by
  unfold p3bsSingleShift
  rw [p3i_coeff_add,p3i_pair_mask_coeff,p3g_address_odd]
  change c (J A) (od n) + c (T (M even (ng (J A)))) (od n) = _
  rw [p3i_pair_J_odd]
  cases n with
  | nil =>
    change c A TreeN.zero + c (T (M even (ng (J A)))) TreeN.one = _
    rw [p3bh_shift_one,add_zero]; rfl
  | cons z n =>
    cases z
    change c A (ev (TreeN.succ n)) + c (T (M even (ng (J A)))) (od (TreeN.succ n)) = _
    rw [p3bh_shift_odd,p3i_pair_mask_coeff,p3g_address_odd]
    change c A (ev (TreeN.succ n)) + 𝟘 = _
    exact add_zero _

theorem p3bs_single_shift_even (A : V) (n : TreeN) : c (F A) (ev (TreeN.succ n)) = c A (od n) := by
  unfold p3bsSingleShift
  rw [p3i_coeff_add,p3i_pair_mask_coeff,p3g_address_even,p3bh_shift_even,p3i_pair_mask_coeff,p3g_address_even]
  change (𝟘 : TreeR QStar) + c (ng (J A)) (ev n) = _
  rw [zero_add,p3i_coeff_neg,p3i_pair_J_even,neg_neg]

theorem p3bs_single_back_even (A : V) (n : TreeN) : c (G A) (ev n) = c A (od n) := by
  unfold p3bsSingleBack
  rw [p3i_coeff_add,p3i_pair_mask_coeff,p3i_pair_mask_coeff,p3g_address_even]
  change c (ng (J A)) (ev n) + 𝟘 = _
  rw [add_zero,p3i_coeff_neg,p3i_pair_J_even,neg_neg]

theorem p3bs_single_back_odd (A : V) (n : TreeN) : c (G A) (od n) = c A (ev (TreeN.succ n)) := by
  unfold p3bsSingleBack
  rw [p3i_coeff_add,p3i_pair_mask_coeff,p3i_pair_mask_coeff,p3g_address_odd]
  change (𝟘 : TreeR QStar) + c (J (B A)) (od n) = _
  rw [zero_add,p3i_pair_J_odd,p3bi_back_even]

theorem p3bs_single_shift_square (A : V) : F (F A) = T A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (F (F A)) i = c (T A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (F (F A)) TreeN.zero = c (T A) TreeN.zero
      rw [p3bs_single_shift_zero,p3bh_shift_zero]
    | cons z n =>
      cases z
      change c (F (F A)) (ev (TreeN.succ n)) = c (T A) (ev (TreeN.succ n))
      rw [p3bs_single_shift_even,p3bs_single_shift_odd,p3bh_shift_even]
  · rw [p3bs_single_shift_odd]
    cases n with
    | nil =>
      change c (F A) TreeN.zero = c (T A) TreeN.one
      rw [p3bs_single_shift_zero,p3bh_shift_one]
    | cons z n =>
      cases z
      change c (F A) (ev (TreeN.succ n)) = c (T A) (od (TreeN.succ n))
      rw [p3bs_single_shift_even,p3bh_shift_odd]

theorem p3bs_single_back_return (A : V) : G (F A) = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G (F A)) i = c A i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3bs_single_back_even,p3bs_single_shift_odd]
  · rw [p3bs_single_back_odd,p3bs_single_shift_even]

theorem p3bs_single_back_square (A : V) : G (G A) = B A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G (G A)) i = c (B A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3bs_single_back_even,p3bs_single_back_odd,p3bi_back_even]
  · rw [p3bs_single_back_odd,p3bs_single_back_even,p3bi_back_odd]

theorem p3bs_single_image_iff (A : V) : (∃ X : V, F X = A) ↔ c A TreeN.zero = 𝟘 := by
  constructor
  · rintro ⟨X,rfl⟩
    exact p3bs_single_shift_zero o b x ρ X
  · intro h
    refine ⟨G A,?_⟩
    apply p3h_pair_coefficient_ext o b x ρ
    intro i
    change c (F (G A)) i = c A i
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · cases n with
      | nil =>
        change c (F (G A)) TreeN.zero = c A TreeN.zero
        rw [p3bs_single_shift_zero,h]
      | cons z n =>
        cases z
        change c (F (G A)) (ev (TreeN.succ n)) = c A (ev (TreeN.succ n))
        rw [p3bs_single_shift_even,p3bs_single_back_odd]
    · rw [p3bs_single_shift_odd,p3bs_single_back_even]

theorem p3bs_single_J_noncommute : J (F (u TreeN.zero)) ≠ F (J (u TreeN.zero)) := by
  intro h
  have he := congrArg (fun A : V => c A TreeN.zero) h
  change c (J (F (u TreeN.zero))) (ev TreeN.zero) = c (F (J (u TreeN.zero))) TreeN.zero at he
  rw [p3i_pair_J_even,p3bs_single_shift_odd,p3bs_single_shift_zero] at he
  change -c (u TreeN.zero) TreeN.zero = 𝟘 at he
  rw [p3k_unit_coefficient_self] at he
  have hh := congrArg (fun z : TreeR QStar => -z) he
  rw [neg_neg,neg_zero] at hh
  exact TreeR.zero_ne_one hh.symm

theorem p3bs_signed_single_noncommute (σ : TreeN → Bool) :
    p3vSignedJ o b x ρ σ (F (u TreeN.zero)) ≠ F (p3vSignedJ o b x ρ σ (u TreeN.zero)) := by
  intro h
  have he := congrArg (fun A : V => c A TreeN.zero) h
  change c (p3vSignedJ o b x ρ σ (F (u TreeN.zero))) (ev TreeN.zero) = c (F (p3vSignedJ o b x ρ σ (u TreeN.zero))) TreeN.zero at he
  rw [p3v_signed_coeff_even,p3bs_single_shift_odd,p3bs_single_shift_zero] at he
  change -(p3iSign (σ TreeN.zero) * c (u TreeN.zero) TreeN.zero) = 𝟘 at he
  rw [p3k_unit_coefficient_self,mul_one] at he
  cases hs : σ TreeN.zero with
  | false =>
    rw [hs] at he
    change -(-𝟙 : TreeR QStar) = 𝟘 at he
    rw [neg_neg] at he
    exact TreeR.zero_ne_one he.symm
  | true =>
    rw [hs] at he
    change -(𝟙 : TreeR QStar) = 𝟘 at he
    have hh := congrArg (fun z : TreeR QStar => -z) he
    rw [neg_neg,neg_zero] at hh
    exact TreeR.zero_ne_one hh.symm

local notation "E" => p3hPairE o b x ρ

private theorem p3bs_shift_even_mask (A : V) : M even (T A) = T (M even A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (M even (T A)) i = c (T (M even A)) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (M even (T A)) TreeN.zero = c (T (M even A)) TreeN.zero
      rw [p3i_pair_mask_coeff,p3bh_shift_zero o b x ρ (M even A)]
      change c (T A) TreeN.zero = 𝟘
      exact p3bh_shift_zero o b x ρ A
    | cons z n =>
      cases z
      change c (M even (T A)) (ev (TreeN.succ n)) = c (T (M even A)) (ev (TreeN.succ n))
      rw [p3i_pair_mask_coeff,p3bh_shift_even o b x ρ A n,p3bh_shift_even o b x ρ (M even A) n,p3i_pair_mask_coeff,p3g_address_even,p3g_address_even] <;> rfl
  · cases n with
    | nil =>
      change c (M even (T A)) TreeN.one = c (T (M even A)) TreeN.one
      rw [p3i_pair_mask_coeff,p3bh_shift_one o b x ρ (M even A)] <;> rfl
    | cons z n =>
      cases z
      change c (M even (T A)) (od (TreeN.succ n)) = c (T (M even A)) (od (TreeN.succ n))
      rw [p3i_pair_mask_coeff,p3bh_shift_odd o b x ρ A n,p3bh_shift_odd o b x ρ (M even A) n,p3i_pair_mask_coeff,p3g_address_odd,p3g_address_odd] <;> rfl

private theorem p3bs_even_mask_neg (A : V) : M even (ng A) = ng (M even A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (M even (ng A)) i = c (ng (M even A)) i
  rw [p3i_pair_mask_coeff,p3i_coeff_neg,p3i_coeff_neg,p3i_pair_mask_coeff]
  cases (p3gPairAddress i).2
  · rfl
  · change (𝟘 : TreeR QStar) = -𝟘; rw [neg_zero]

private theorem p3bs_masks_orthogonal (A Y : V) : E (M odd A) (M even Y) = 𝟘 := by
  apply p3ak_disjoint_masks_orthogonal o b x ρ odd even
  intro i h
  cases hi : (p3gPairAddress i).2
  · rfl
  · change (!(p3gPairAddress i).2) = true at h
    rw [hi] at h
    cases h

theorem p3bs_single_shift_energy (A : V) : E (F A) (F A) = E A A := by
  unfold p3bsSingleShift
  have ho : E (M odd (J A)) (T (M even (ng (J A)))) = 𝟘 := by
    rw [← p3bs_shift_even_mask]
    exact p3bs_masks_orthogonal o b x ρ _ _
  rw [p3ak_orthogonal_energy_add o b x ρ _ _ ho]
  have he : E (T (M even (ng (J A)))) (T (M even (ng (J A)))) = E (M even (ng (J A))) (M even (ng (J A))) :=
    p3bh_shift_pair o b x ρ _ _
  rw [he,p3bs_even_mask_neg]
  have hn : E (ng (M even (J A))) (ng (M even (J A))) = E (M even (J A)) (M even (J A)) := by
    unfold p3hPairE
    rw [p3h_pair_realize_neg,omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg]
  rw [hn]
  have hs := p3ak_orthogonal_energy_add o b x ρ (M odd (J A)) (M even (J A)) (p3bs_masks_orthogonal o b x ρ _ _)
  rw [p3j_mask_complement] at hs
  rw [← hs,p3h_pair_J_isometry]

theorem p3bs_single_shift_add (A Y : V) : F (ad A Y) = ad (F A) (F Y) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (F (ad A Y)) i = c (ad (F A) (F Y)) i
  rw [p3i_coeff_add]
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (F (ad A Y)) TreeN.zero = c (F A) TreeN.zero + c (F Y) TreeN.zero
      rw [p3bs_single_shift_zero,p3bs_single_shift_zero,p3bs_single_shift_zero,zero_add]
    | cons z n =>
      cases z
      change c (F (ad A Y)) (ev (TreeN.succ n)) = c (F A) (ev (TreeN.succ n)) + c (F Y) (ev (TreeN.succ n))
      rw [p3bs_single_shift_even,p3bs_single_shift_even,p3bs_single_shift_even,p3i_coeff_add]
  · rw [p3bs_single_shift_odd,p3bs_single_shift_odd,p3bs_single_shift_odd,p3i_coeff_add]

theorem p3bs_single_shift_pair (A Y : V) : E (F A) (F Y) = E A Y := by
  unfold p3hPairE omegaHaarCompletion_pair
  rw [← p3h_pair_realize_add,← p3bs_single_shift_add]
  have he (X : V) : omegaHaarCompletion_energy o (p3hPairRealize o b x ρ (F X)) = omegaHaarCompletion_energy o (p3hPairRealize o b x ρ X) := by
    rw [← omegaHaarCompletion_pair_self o (p3hPairRealize o b x ρ (F X)),← omegaHaarCompletion_pair_self o (p3hPairRealize o b x ρ X)]
    exact p3bs_single_shift_energy o b x ρ X
  rw [he (ad A Y),he A,he Y,p3h_pair_realize_add]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bsSingleShift
#print axioms LocalStar.Rootless.p3bsSingleBack
#print axioms LocalStar.Rootless.p3bs_single_shift_zero
#print axioms LocalStar.Rootless.p3bs_single_shift_odd
#print axioms LocalStar.Rootless.p3bs_single_shift_even
#print axioms LocalStar.Rootless.p3bs_single_back_even
#print axioms LocalStar.Rootless.p3bs_single_back_odd
#print axioms LocalStar.Rootless.p3bs_single_shift_square
#print axioms LocalStar.Rootless.p3bs_single_back_return
#print axioms LocalStar.Rootless.p3bs_single_back_square
#print axioms LocalStar.Rootless.p3bs_single_image_iff
#print axioms LocalStar.Rootless.p3bs_single_J_noncommute
#print axioms LocalStar.Rootless.p3bs_signed_single_noncommute
#print axioms LocalStar.Rootless.p3bs_single_shift_energy
#print axioms LocalStar.Rootless.p3bs_single_shift_add
#print axioms LocalStar.Rootless.p3bs_single_shift_pair
