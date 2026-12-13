import Phase3_0154.SharedRecordCutVisibility

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "J" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "v" => ffDarkRow

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def ffFirstResponseEffect (o : N) (b : Bool) (x : H o) : H o :=
    S o (B o (v o b) x) (v o b)

def ffFirstResponseUnregistered (o : N) (x : H o) : H o :=
    D o x (J o (ffFirstResponseEffect o false x) (ffFirstResponseEffect o true x))

theorem ff_first_response_effect_symmetric (o : N) (b : Bool) (x y : H o) :
    B o (ffFirstResponseEffect o b x) y = B o x (ffFirstResponseEffect o b y) := by
    unfold ffFirstResponseEffect
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm o x (v o b),mul_comm]

theorem ff_first_response_unregistered_symmetric (o : N) (x y : H o) :
    B o (ffFirstResponseUnregistered o x) y = B o x (ffFirstResponseUnregistered o y) := by
    unfold ffFirstResponseUnregistered
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        ff_first_response_effect_symmetric,ff_first_response_effect_symmetric]

theorem ff_first_response_effect_energy (o : N) (b : Bool) (x : H o) :
    B o x (ffFirstResponseEffect o b x) = ffDarkWeight o b x := by
    unfold ffFirstResponseEffect ffDarkWeight
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm o x (v o b)]

theorem ff_first_response_effect_positive (o : N) (b : Bool) (x : H o) :
    𝟘 ≤ B o x (ffFirstResponseEffect o b x) := by
    rw [ff_first_response_effect_energy]
    exact omegaReal_square_nonneg _

theorem ff_first_response_unregistered_energy (o : N) (x : H o) :
    B o x (ffFirstResponseUnregistered o x) = B o x x + -(ffDarkTotal o x) := by
    unfold ffFirstResponseUnregistered ffDarkTotal
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        ff_first_response_effect_energy,ff_first_response_effect_energy]

theorem ff_first_response_effect_complete (o : N) (x : H o) :
    J o (ffFirstResponseUnregistered o x)
      (J o (ffFirstResponseEffect o false x) (ffFirstResponseEffect o true x)) = x := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    unfold ffFirstResponseUnregistered
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        add_assoc,neg_add_cancel,add_zero]

theorem ff_first_response_effect_square (o : N) (b : Bool) (x : H o) :
    ffFirstResponseEffect o b (ffFirstResponseEffect o b x) =
        S o ffDarkRate (ffFirstResponseEffect o b x) := by
    unfold ffFirstResponseEffect
    rw [omegaHaarCompletion_pair_scale_right,ff_dark_row_gram,ite_eq_left rfl,
        omegaHaarCompletion_scale_mul,mul_comm (B o (v o b) x) ffDarkRate]

theorem ff_first_response_effect_cross (o : N) (b c : Bool) (h : b ≠ c) (x : H o) :
    ffFirstResponseEffect o b (ffFirstResponseEffect o c x) = Z o := by
    unfold ffFirstResponseEffect
    rw [omegaHaarCompletion_pair_scale_right,ff_dark_row_gram,ite_eq_right h,
        mul_zero,omegaHaarCompletion_scale_zero]

theorem ff_first_response_effect_on_row (o : N) (b c : Bool) :
    ffFirstResponseEffect o b (v o c) = if b = c then S o ffDarkRate (v o c) else Z o := by
    unfold ffFirstResponseEffect
    rw [ff_dark_row_gram]
    by_cases h : b = c
    · subst c
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right h,ite_eq_right h,omegaHaarCompletion_scale_zero]

theorem ff_first_response_floor_value : (𝟙 : TreeR QStar) + -ffDarkRate = ffCutVisibleRate := by
    unfold ffDarkRate ffDarkRateQ ffCutVisibleRate
    rw [← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem ff_first_response_floor (o : N) (x : H o) :
    ffCutVisibleRate * B o x x ≤ B o x (ffFirstResponseUnregistered o x) := by
    let E := B o x x
    let C := ffDarkRate
    let W := ffDarkTotal o x
    let R := (𝟙 : TreeR QStar) + -C
    have hc : W ≤ C*E := ff_dark_coeff_capacity o x
    have h := TreeR.add_le_add_right (-W) hc
    rw [add_neg_cancel] at h
    have h' := TreeR.add_le_add_left (R*E) h
    rw [add_zero,← add_assoc,← right_distrib] at h'
    have hRC : R+C = 𝟙 := by unfold R; rw [add_assoc,neg_add_cancel,add_zero]
    rw [hRC,one_mul] at h'
    rw [ff_first_response_unregistered_energy,← ff_first_response_floor_value]
    exact h'

theorem ff_first_response_unregistered_positive (o : N) (x : H o) :
    𝟘 ≤ B o x (ffFirstResponseUnregistered o x) := by
    have hr := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_pair_nonneg o x)
        (omegaReal_square_nonneg ffDarkRho)
    rw [mul_zero,ff_cut_rho_square,mul_comm (B o x x)] at hr
    exact TreeR.le_trans hr (ff_first_response_floor o x)

theorem ff_first_response_floor_attains (o : N) (b : Bool) :
    let x := v o b
    B o x (ffFirstResponseUnregistered o x) = ffCutVisibleRate * B o x x := by
    dsimp only
    rw [ff_first_response_unregistered_energy,ff_dark_coeff_attains,← ff_first_response_floor_value,
        right_distrib,one_mul,neg_mul]

theorem ff_first_response_unregistered_on_row (o : N) (b : Bool) :
    ffFirstResponseUnregistered o (v o b) = S o ffCutVisibleRate (v o b) := by
    have h : J o (ffFirstResponseEffect o false (v o b)) (ffFirstResponseEffect o true (v o b)) =
        S o ffDarkRate (v o b) := by
      rw [ff_first_response_effect_on_row,ff_first_response_effect_on_row]
      cases b
      · rw [ite_eq_left rfl,ite_eq_right (Ne.symm Bool.false_ne_true),omegaHaarCompletion_add_zero]
      · rw [ite_eq_right Bool.false_ne_true,ite_eq_left rfl,omegaHaarCompletion_zero_add]
    unfold ffFirstResponseUnregistered
    rw [h,← ff_first_response_floor_value]
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,right_distrib,one_mul,neg_mul]

theorem ff_first_response_registered_read (z : TreeZ) (b : Bool) (x : H (oZ z))
    (hx : ffBothCutDark (oZ z) x) :
    B (oZ z) x (ffFirstResponseEffect (oZ z) b x) =
      ffDualWeight z b TreeN.one (ffAutoDual z x) := by
    rw [ff_first_response_effect_energy,ff_aut_dual_entry,
        ← ff_dark_row_adjoint (oZ z) b x hx] <;> rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_first_response_effect_symmetric
#print axioms LocalStar.Rootless.ff_first_response_unregistered_symmetric
#print axioms LocalStar.Rootless.ff_first_response_effect_positive
#print axioms LocalStar.Rootless.ff_first_response_effect_complete
#print axioms LocalStar.Rootless.ff_first_response_effect_square
#print axioms LocalStar.Rootless.ff_first_response_effect_cross
#print axioms LocalStar.Rootless.ff_first_response_floor
#print axioms LocalStar.Rootless.ff_first_response_floor_attains
#print axioms LocalStar.Rootless.ff_first_response_registered_read

#print axioms LocalStar.Rootless.ff_first_response_unregistered_positive

#print axioms LocalStar.Rootless.ff_first_response_unregistered_on_row
