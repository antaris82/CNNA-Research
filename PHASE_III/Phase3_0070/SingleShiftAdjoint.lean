import Phase3_0069.SingleDepthShift

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3btHeadMask : TreeN → Bool
  | [] => true
  | _::_ => false

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "F" => p3bsSingleShift o b x ρ
local notation "G" => p3bsSingleBack o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "D" => (M p3btHeadMask)
local notation "C" => (M (fun i => !(p3btHeadMask i)))
local notation "ad" => p3hPairAdd o b x ρ
local notation "sc" => p3hPairScale o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice
local notation "od" => (fun n => TreeN.succ (ev n))

theorem p3bt_single_shift_back_mask (A : V) : F (G A) = C A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (F (G A)) i = c (C A) i
  rw [p3i_pair_mask_coeff]
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (F (G A)) TreeN.zero = 𝟘
      exact p3bs_single_shift_zero o b x ρ _
    | cons z n =>
      cases z
      change c (F (G A)) (ev (TreeN.succ n)) = c A (ev (TreeN.succ n))
      rw [p3bs_single_shift_even,p3bs_single_back_odd]
  · change c (F (G A)) (od n) = c A (od n)
    rw [p3bs_single_shift_odd,p3bs_single_back_even]

theorem p3bt_single_defect_split (A : V) : ad (D A) (F (G A)) = A := by
  rw [p3bt_single_shift_back_mask]
  exact p3j_mask_complement o b x ρ p3btHeadMask A

theorem p3bt_single_defect_orthogonal (A Y : V) : E (D A) (F Y) = 𝟘 := by
  have h : F Y = C (F Y) := by
    rw [← p3bt_single_shift_back_mask,p3bs_single_back_return]
  rw [h]
  apply p3ak_disjoint_masks_orthogonal
  intro i hi
  cases i with
  | nil => cases hi
  | cons z n => rfl

theorem p3bt_single_shift_adjoint (A Y : V) : E (F A) Y = E A (G Y) := by
  calc
    E (F A) Y = E (F A) (ad (D Y) (F (G Y))) := congrArg (E (F A)) (p3bt_single_defect_split o b x ρ Y).symm
    _ = E (F A) (D Y) + E (F A) (F (G Y)) := p3h_pair_E_add_right o b x ρ _ _ _
    _ = E A (G Y) := by
      rw [p3m_pair_symm o b x ρ (F A) (D Y),p3bt_single_defect_orthogonal,zero_add]
      exact p3bs_single_shift_pair o b x ρ _ _

theorem p3bt_single_defect_coordinates (A : V) : D A = sc (c A TreeN.zero) (u TreeN.zero) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D A) i = c (sc (c A TreeN.zero) (u TreeN.zero)) i
  rw [p3i_pair_mask_coeff,p3i_coeff_scale]
  cases i with
  | nil =>
    change c A TreeN.zero = c A TreeN.zero * c (u TreeN.zero) TreeN.zero
    rw [p3k_unit_coefficient_self,mul_one]
  | cons z n =>
    cases z
    change (𝟘 : TreeR QStar) = c A TreeN.zero * c (u TreeN.zero) (TreeN.succ n)
    rw [p3bi_unit_coeff_distinct o b x ρ _ TreeN.zero (by intro h; cases h),mul_zero]

theorem p3bt_single_defect_energy (A : V) : E A A = E (D A) (D A) + E (G A) (G A) := by
  calc
    E A A = E (ad (D A) (F (G A))) (ad (D A) (F (G A))) := by rw [p3bt_single_defect_split]
    _ = E (D A) (D A) + E (F (G A)) (F (G A)) := p3ak_orthogonal_energy_add o b x ρ _ _ (p3bt_single_defect_orthogonal o b x ρ A (G A))
    _ = _ := by rw [p3bs_single_shift_pair]

theorem p3bt_single_shift_succ (A : V) (n : TreeN) : c (F A) (TreeN.succ n) = c A n := by
  rcases p3i_index_cases n with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact p3bs_single_shift_odd o b x ρ A k
  · change c (F A) (ev (TreeN.succ k)) = c A (od k)
    exact p3bs_single_shift_even o b x ρ A k

theorem p3bt_single_back_succ (A : V) (n : TreeN) : c (G A) n = c A (TreeN.succ n) := by
  rcases p3i_index_cases n with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact p3bs_single_back_even o b x ρ A k
  · change c (G A) (od k) = c A (ev (TreeN.succ k))
    exact p3bs_single_back_odd o b x ρ A k

theorem p3bt_single_back_add (A Y : V) : G (ad A Y) = ad (G A) (G Y) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G (ad A Y)) i = c (ad (G A) (G Y)) i
  rw [p3bt_single_back_succ,p3i_coeff_add,p3i_coeff_add,p3bt_single_back_succ,p3bt_single_back_succ]

theorem p3bt_single_back_scale (r : TreeR QStar) (A : V) : G (sc r A) = sc r (G A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G (sc r A)) i = c (sc r (G A)) i
  rw [p3bt_single_back_succ,p3i_coeff_scale,p3i_coeff_scale,p3bt_single_back_succ]

theorem p3bt_single_shift_scale (r : TreeR QStar) (A : V) : F (sc r A) = sc r (F A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (F (sc r A)) i = c (sc r (F A)) i
  rw [p3i_coeff_scale]
  cases i with
  | nil => change c (F (sc r A)) TreeN.zero = r * c (F A) TreeN.zero; rw [p3bs_single_shift_zero,p3bs_single_shift_zero,mul_zero]
  | cons z n =>
    cases z
    change c (F (sc r A)) (TreeN.succ n) = r * c (F A) (TreeN.succ n)
    rw [p3bt_single_shift_succ,p3bt_single_shift_succ,p3i_coeff_scale]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3btHeadMask
#print axioms LocalStar.Rootless.p3bt_single_shift_back_mask
#print axioms LocalStar.Rootless.p3bt_single_defect_split
#print axioms LocalStar.Rootless.p3bt_single_defect_orthogonal
#print axioms LocalStar.Rootless.p3bt_single_shift_adjoint
#print axioms LocalStar.Rootless.p3bt_single_defect_coordinates
#print axioms LocalStar.Rootless.p3bt_single_defect_energy
#print axioms LocalStar.Rootless.p3bt_single_shift_succ
#print axioms LocalStar.Rootless.p3bt_single_back_succ
#print axioms LocalStar.Rootless.p3bt_single_back_add
#print axioms LocalStar.Rootless.p3bt_single_back_scale
#print axioms LocalStar.Rootless.p3bt_single_shift_scale
