import Phase3_0070.SingleShiftAdjoint
import Phase3_0013.OrderedPair

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "F" => p3bsSingleShift o b x ρ
local notation "G" => p3bsSingleBack o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "sc" => p3hPairScale o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "Z" => p3hPairZero o b x ρ
local notation "D" => (p3iPairMask o b x ρ p3btHeadMask)

theorem p3bu_zero_coefficient (n : TreeN) : c Z n = 𝟘 := by
  unfold p3iPairCoefficient
  rw [p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_right]

theorem p3bu_back_kernel_head (A : V) (h : G A = Z) : D A = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D A) i = c A i
  rw [p3i_pair_mask_coeff]
  cases i with
  | nil => rfl
  | cons z n =>
    cases z
    change (𝟘 : TreeR QStar) = c A (TreeN.succ n)
    rw [← p3bt_single_back_succ,h,p3bu_zero_coefficient]

theorem p3bu_back_kernel_line (A : V) (h : G A = Z) : A = sc (c A TreeN.zero) (u TreeN.zero) :=
  (p3bu_back_kernel_head o b x ρ A h).symm.trans (p3bt_single_defect_coordinates o b x ρ A)

theorem p3bu_back_head_zero (a : TreeR QStar) : G (sc a (u TreeN.zero)) = Z := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G (sc a (u TreeN.zero))) i = c Z i
  rw [p3bt_single_back_succ,p3i_coeff_scale,p3j_unit_offdiag o b x ρ _ TreeN.zero (by intro h; cases h),mul_zero,p3bu_zero_coefficient]

theorem p3bu_back_kernel_iff (A : V) : G A = Z ↔ ∃ a : TreeR QStar, A = sc a (u TreeN.zero) := by
  constructor
  · intro h
    exact ⟨c A TreeN.zero,p3bu_back_kernel_line o b x ρ A h⟩
  · rintro ⟨a,rfl⟩
    exact p3bu_back_head_zero o b x ρ a

theorem p3bu_head_unit_energy : E (u TreeN.zero) (u TreeN.zero) = 𝟙 := by
  rw [← p3m_coeff_pair]
  exact p3k_unit_coefficient_self o b x ρ TreeN.zero

theorem p3bu_back_kernel_pair (A Y : V) (hA : G A = Z) (hY : G Y = Z) :
    E A Y = c A TreeN.zero * c Y TreeN.zero := by
  calc
    E A Y = E (sc (c A TreeN.zero) (u TreeN.zero)) (sc (c Y TreeN.zero) (u TreeN.zero)) :=
      calc
        E A Y = E (sc (c A TreeN.zero) (u TreeN.zero)) Y := congrArg (fun X => E X Y) (p3bu_back_kernel_line o b x ρ A hA)
        _ = _ := congrArg (E (sc (c A TreeN.zero) (u TreeN.zero))) (p3bu_back_kernel_line o b x ρ Y hY)
    _ = _ := by rw [p3m_pair_scale_left,p3h_pair_E_scale_right,p3bu_head_unit_energy,mul_one]

theorem p3bu_back_no_two_orthonormal (A Y : V) (hA : G A = Z) (hY : G Y = Z)
    (ha : E A A = 𝟙) (hy : E Y Y = 𝟙) (horth : E A Y = 𝟘) : False := by
  rw [p3bu_back_kernel_pair o b x ρ A A hA hA] at ha
  rw [p3bu_back_kernel_pair o b x ρ Y Y hY hY] at hy
  rw [p3bu_back_kernel_pair o b x ρ A Y hA hY] at horth
  have hn : c A TreeN.zero ≠ 𝟘 := by
    intro h
    rw [h,zero_mul] at ha
    exact TreeR.zero_ne_one ha
  have hz := TreeR.eq_zero_of_mul_eq_zero_of_ne hn horth
  rw [hz,zero_mul] at hy
  exact TreeR.zero_ne_one hy

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bu_zero_coefficient
#print axioms LocalStar.Rootless.p3bu_back_kernel_head
#print axioms LocalStar.Rootless.p3bu_back_kernel_line
#print axioms LocalStar.Rootless.p3bu_back_head_zero
#print axioms LocalStar.Rootless.p3bu_back_kernel_iff
#print axioms LocalStar.Rootless.p3bu_head_unit_energy
#print axioms LocalStar.Rootless.p3bu_back_kernel_pair
#print axioms LocalStar.Rootless.p3bu_back_no_two_orthonormal
