import Phase3_0204.FoilO6EnergyTransportBoundary
import TreeAnalysis.ApproxClosure

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "C" => ffO6LadderCount
local notation "R" => ffO6WindowReciprocal
local notation "G" => ffO6TaperGain
local notation "L" => ffO6TaperLevel

private theorem vac_count_succ (j : TreeN) : C (s j) = 𝟙 + C j := by
    change ofQ ((𝟙 : QStar) + natCast j) = 𝟙 + C j
    rw [ofQ_add,ofQ_one]
    rfl

private theorem vac_count_le (j k : TreeN) (h : TreeN.PathLE j k) : C j ≤ C k := by
    apply TreeR.ofQ_le_ofQ
    rcases TreeN.lt_or_eq_or_gt j k with hl | he | hg
    · exact TOField.le_of_lt (TOField.natCast_lt hl)
    · rw [he]; exact TOField.le_refl _
    · exact False.elim (TreeN.not_lt_of_le h hg)

private theorem vac_mul_nonneg (a b : F) (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a*b := by
    have h := TreeR.mul_le_mul_of_nonneg_left hb ha
    rw [mul_zero,mul_comm b a] at h
    exact h

private theorem vac_add_nonneg {a b : F} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a+b := by
    have h := TreeR.add_le_add_right a hb
    rw [zero_add,add_comm b a] at h
    exact TreeR.le_trans ha h

theorem ff_o6_vac_window_balance (r : F) (m j : TreeN) (hm : TreeN.PathLT o m) :
    L r m j = r + ((r+r)*C j)*(R m*(C m + -C j)) := by
    cases j with
    | nil =>
        change G r m o = r + ((r+r)*C o)*(R m*(C m + -C o))
        rw [ff_o6_taper_gain_first r m hm, show C o = 𝟘 from ofQ_zero, mul_zero,
            zero_mul, add_zero]
    | cons h j =>
        cases h
        have hMR : R m*C m = 𝟙 := ff_o6_window_reciprocal_count m hm
        change G r m (s j) + G r m j = _
        unfold ffO6TaperGain
        rw [vac_count_succ (s j)]
        have hh : C j = C (s j) + -𝟙 := by
            rw [vac_count_succ,add_comm 𝟙 (C j),add_assoc,add_neg_cancel,add_zero]
        rw [hh]
        let M := PE.var o
        let J := PE.var (s o)
        let I := PE.var (s (s o))
        let A := PE.var (s (s (s o)))
        have hc : polyCheck
            ((((M + -J)*(PE.one+J))*I)*A + ((((M + -(J + -PE.one))*J)*I)*A))
            (((I*M)*A)+(((A+A)*J)*(I*(M + -J)))) = true := by decide +kernel
        have he := polyCheck_sound (ρ := lookup [C m,C (s j),R m,r]) hc
        change _ = ((R m*C m)*r)+(((r+r)*C (s j))*(R m*(C m + -C (s j)))) at he
        rw [hMR,one_mul] at he
        exact he

theorem ff_o6_vac_window_lower (r : F) (m j : TreeN) (hm : TreeN.PathLT o m)
    (hj : TreeN.PathLE j m) (hr : 𝟘 ≤ r) : r ≤ L r m j := by
    have hJ : 𝟘 ≤ C j := by
        have h := vac_count_le o j (TreeN.zero_le _)
        rw [show C o = 𝟘 from ofQ_zero] at h
        exact h
    have hI : 𝟘 ≤ R m := by
        change ofQ (𝟘 : QStar) ≤ ofQ (inv (natCast m : QStar))
        exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos hm)))
    have hD := TreeR.add_le_add_right (-C j) (vac_count_le j m hj)
    rw [add_neg_cancel] at hD
    have hh := vac_mul_nonneg _ _ (vac_mul_nonneg _ _ (vac_add_nonneg hr hr) hJ)
        (vac_mul_nonneg _ _ hI hD)
    rw [ff_o6_vac_window_balance r m j hm]
    have h := TreeR.add_le_add_right r hh
    rw [zero_add,add_comm (((r+r)*C j)*(R m*(C m + -C j))) r] at h
    exact h

theorem ff_o6_vac_window_interior (r : F) (hr : 𝟘 < r) (m j : TreeN)
    (hj : TreeN.PathLT o j) (hjm : TreeN.PathLT j m) : r < L r m j := by
    have hm := TreeN.lt_trans hj hjm
    have hJ : 𝟘 < C j := by
        change ofQ (𝟘 : QStar) < ofQ (natCast j)
        exact TreeR.ofQ_lt_ofQ (TOField.natCast_pos hj)
    have hI : 𝟘 < R m := by
        change ofQ (𝟘 : QStar) < ofQ (inv (natCast m : QStar))
        exact TreeR.ofQ_lt_ofQ (TOField.inv_pos (TOField.natCast_pos hm))
    have hjm' : C j < C m := TreeR.ofQ_lt_ofQ (TOField.natCast_lt hjm)
    have hD := TreeR.add_lt_add_right (-C j) hjm'
    rw [add_neg_cancel] at hD
    have hR := TreeR.add_lt_add_right r hr
    rw [zero_add] at hR
    have h := TreeR.mul_pos (TreeR.mul_pos (TreeR.lt_trans hr hR) hJ) (TreeR.mul_pos hI hD)
    rw [ff_o6_vac_window_balance r m j hm]
    have hh := TreeR.add_lt_add_right r h
    rw [zero_add,add_comm (((r+r)*C j)*(R m*(C m + -C j))) r] at hh
    exact hh

def ffO6ArmLevel (r : F) (j : TreeN) : F := r+(r+r)*C j

theorem ff_o6_vac_fixed_mode_error (r : F) (m j : TreeN) (hm : TreeN.PathLT o m) :
    L r m j = ffO6ArmLevel r j + -((r+r)*C j*C j*R m) := by
    rw [ff_o6_vac_window_balance r m j hm]
    have hMR : R m*C m = 𝟙 := ff_o6_window_reciprocal_count m hm
    let M := PE.var o
    let J := PE.var (s o)
    let I := PE.var (s (s o))
    let A := PE.var (s (s (s o)))
    have hc : polyCheck
        (A+(((A+A)*J)*(I*(M + -J))))
        ((A+((A+A)*J)*(I*M)) + -((A+A)*J*J*I)) = true := by decide +kernel
    have he := polyCheck_sound (ρ := lookup [C m,C j,R m,r]) hc
    change _ = (r+((r+r)*C j)*(R m*C m)) + -((r+r)*C j*C j*R m) at he
    rw [hMR,mul_one] at he
    exact he

theorem ff_o6_vac_arm_zero (r : F) : ffO6ArmLevel r o = r := by
    unfold ffO6ArmLevel
    rw [show C o = 𝟘 from ofQ_zero,mul_zero,add_zero]

theorem ff_o6_vac_arm_step (r : F) (j : TreeN) :
    ffO6ArmLevel r (s j) = ffO6ArmLevel r j+(r+r) := by
    unfold ffO6ArmLevel
    rw [vac_count_succ,left_distrib,mul_one,← add_assoc,add_comm r (r+r),
        add_assoc,add_comm (r+r)]

theorem ff_o6_vac_arm_gap (r : F) (hr : 𝟘 ≤ r) (j : TreeN) :
    r+(r+r) ≤ ffO6ArmLevel r (s j) := by
    unfold ffO6ArmLevel
    have hz := vac_count_le o j (TreeN.zero_le _)
    rw [show C o = 𝟘 from ofQ_zero] at hz
    have h := TreeR.add_le_add_right (𝟙 : F) hz
    rw [zero_add,add_comm (C j) 𝟙, ← vac_count_succ j] at h
    have hh := TreeR.mul_le_mul_of_nonneg_left (vac_add_nonneg hr hr) h
    rw [mul_one] at hh
    have ht := TreeR.add_le_add_right r hh
    rw [add_comm (r+r) r,add_comm ((r+r)*C (s j)) r] at ht
    exact ht

private theorem vac_reciprocal_limit : TreeR.ConvergesTo R (𝟘 : F) := by
    intro k
    refine ⟨twoPow k, fun m hm => ?_⟩
    have hpos : (𝟘 : QStar) < natCast (twoPow k) :=
        TOField.natCast_pos (TreeN.lt_of_le_of_lt (TreeN.zero_le k) (lt_twoPow k))
    have hmp := TOField.lt_of_lt_of_le hpos (TOField.natCast_le hm)
    have hI : R m ≤ ofQ (eps k) :=
        TreeR.ofQ_le_ofQ (TOField.inv_le_inv hpos (TOField.natCast_le hm))
    have hz : (𝟘 : F) ≤ R m :=
        TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos hmp))
    rw [zero_add]
    exact ⟨hI,vac_add_nonneg hz (TreeR.ofQ_le_ofQ (eps_nonneg k))⟩

private theorem vac_constant (x : F) : TreeR.ConvergesTo (fun _ => x) x := by
    intro k
    have he : (𝟘 : F) ≤ ofQ (eps k) := TreeR.ofQ_le_ofQ (eps_nonneg k)
    have h := TreeR.add_le_add_right x he
    rw [zero_add,add_comm _ x] at h
    exact ⟨o,fun _ _ => ⟨h,h⟩⟩

theorem ff_o6_vac_fixed_mode_limit (r : F) (j : TreeN) :
    TreeR.ConvergesTo (fun m => L r m j) (ffO6ArmLevel r j) := by
    have h := TreeR.converges_add (vac_constant (ffO6ArmLevel r j))
        (TreeR.converges_neg (TreeR.converges_mul (vac_constant ((r+r)*C j*C j))
            vac_reciprocal_limit))
    rw [mul_zero,neg_zero,add_zero] at h
    intro k
    obtain ⟨n,hn⟩ := h k
    refine ⟨s n, fun m hm => ?_⟩
    have hp := TreeN.lt_of_le_of_lt (TreeN.zero_le n) (TreeN.lt_succ_self n)
    dsimp only
    rw [ff_o6_vac_fixed_mode_error r m j (TreeN.lt_of_lt_of_le hp hm)]
    exact hn m (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self n)) hm)

theorem ff_o6_vac_arm_strict_above (r : F) (hr : 𝟘 < r) (j : TreeN) :
    r < ffO6ArmLevel r (s j) := by
    have hh := TreeR.add_lt_add_right r hr
    rw [zero_add] at hh
    have hp := TreeR.lt_trans hr hh
    have h := TreeR.add_lt_add_right r hp
    rw [zero_add,add_comm (r+r) r] at h
    exact TreeR.lt_of_lt_of_le h (ff_o6_vac_arm_gap r (TreeR.le_of_lt hr) j)

def ffO6ArmExcitedMass : List (TreeN × F) → F
    | [] => 𝟘
    | ([],_) :: xs => ffO6ArmExcitedMass xs
    | (_ :: _,a) :: xs => a*a+ffO6ArmExcitedMass xs

def ffO6ArmExcessForm (r : F) : List (TreeN × F) → F
    | [] => 𝟘
    | (j,a) :: xs => ((r+r)*C j)*(a*a)+ffO6ArmExcessForm r xs

theorem ff_o6_vac_finite_form_gap (r : F) (hr : 𝟘 ≤ r) (xs : List (TreeN × F)) :
    (r+r)*ffO6ArmExcitedMass xs ≤ ffO6ArmExcessForm r xs := by
    induction xs with
    | nil =>
        change (r+r)*𝟘 ≤ 𝟘
        rw [mul_zero]
        exact TreeR.le_refl _
    | cons h t ih =>
        rcases h with ⟨j,a⟩
        cases j with
        | nil =>
            change (r+r)*ffO6ArmExcitedMass t ≤
                ((r+r)*C o)*(a*a)+ffO6ArmExcessForm r t
            rw [show C o = 𝟘 from ofQ_zero,mul_zero,zero_mul,zero_add]
            exact ih
        | cons u j =>
            cases u
            change (r+r)*(a*a+ffO6ArmExcitedMass t) ≤
                ((r+r)*C (s j))*(a*a)+ffO6ArmExcessForm r t
            rw [left_distrib]
            have h := ff_o6_vac_arm_gap r hr j
            change r+(r+r) ≤ r+((r+r)*C (s j)) at h
            have hh := TreeR.add_le_add_right (-r) h
            rw [add_comm r (r+r),add_assoc,add_neg_cancel,add_zero,
                add_comm r ((r+r)*C (s j)),add_assoc,add_neg_cancel,add_zero] at hh
            have ha : 𝟘 ≤ a*a := omegaReal_square_nonneg a
            have hb := TreeR.mul_le_mul_of_nonneg_left ha hh
            rw [mul_comm (a*a) (r+r),mul_comm (a*a) ((r+r)*C (s j))] at hb
            exact TreeR.add_le_add hb ih

theorem ff_o6_vac_finite_zero_excited (r : F) (hr : 𝟘 < r)
    (xs : List (TreeN × F)) (hx : ffO6ArmExcessForm r xs = 𝟘) :
    ffO6ArmExcitedMass xs ≤ 𝟘 := by
    have hh := TreeR.add_lt_add_right r hr
    rw [zero_add] at hh
    have hp := TreeR.lt_trans hr hh
    have h := ff_o6_vac_finite_form_gap r (TreeR.le_of_lt hr) xs
    rw [hx, ← mul_zero (r+r)] at h
    apply TreeR.le_of_not_lt
    intro hpos
    have hp2 := TreeR.mul_lt_mul_of_pos_left hp hpos
    exact (TreeR.not_lt_of_le h) hp2

theorem ff_o6_vac_finite_excited_mass_nonneg (xs : List (TreeN × F)) :
    𝟘 ≤ ffO6ArmExcitedMass xs := by
    induction xs with
    | nil => exact TreeR.le_refl _
    | cons h t ih =>
        rcases h with ⟨j,a⟩
        cases j with
        | nil => exact ih
        | cons u j =>
            change 𝟘 ≤ a*a+ffO6ArmExcitedMass t
            exact vac_add_nonneg (omegaReal_square_nonneg a) ih

theorem ff_o6_vac_finite_excess_zero_only_vacuum (r : F) (hr : 𝟘 < r)
    (xs : List (TreeN × F)) (hx : ffO6ArmExcessForm r xs = 𝟘) :
    ffO6ArmExcitedMass xs = 𝟘 :=
    TreeR.le_antisymm (ff_o6_vac_finite_zero_excited r hr xs hx)
        (ff_o6_vac_finite_excited_mass_nonneg xs)

theorem ff_o6_vac_actual_mode_read_limit (p : OmegaNode o) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) (j : TreeN) :
    let v := ffLateralOut p g j
    TreeR.ConvergesTo (fun m => omegaHaarCompletion_pair p v
        (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m v)) (ffO6ArmLevel r j) := by
    dsimp only
    intro k
    obtain ⟨n,hn⟩ := ff_o6_vac_fixed_mode_limit r j k
    refine ⟨TreeN.maxN n j, fun m hm => ?_⟩
    have hj := TreeN.le_of_maxN_le_right hm
    have hN := TreeN.le_of_maxN_le_left hm
    dsimp only
    rw [ff_o6_taper_energy_level p g r hr m j hj,omegaHaarCompletion_pair_scale_right,
        ff_o6_lateral_unit,mul_one]
    exact hn m hN

end LocalStar.Rootless
