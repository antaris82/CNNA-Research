import Phase3_0104.MixedWitness

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless
open Energy FTree Ground

local notation "c" => p3daBinaryChild
local notation "H" => omegaHaarCompletion_pair
local notation "Qₙ" => r249Deep
local notation "M" => p3daBinaryMode
local notation "a" => r249Base

/-- Host test (Claude): the ancestor-matrix entry of the depth-0 binary mode against itself. -/
theorem p3eqHost_self_entry (o : OmegaNode TreeN.zero) :
    H o (M o []) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]) (M o [])) =
      TreeR.ofQ ((inv (𝟙+𝟙) : QStar) * ((inv (𝟙+𝟙) : QStar) *
        r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) := by
  have hh := r249_ancestor_matrix_entry o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
      (TreeN.zero_le _) [c] [c] c c [] [] _ _ (r249_amp_balanced TreeN.zero c)
      (r249_amp_balanced TreeN.zero c) rfl
  change H o (M o []) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]) (M o [])) = _ at hh
  rw [hh]
  have h₁ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [c] = (inv (𝟙+𝟙) : QStar) := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl
  rw [h₁, ← TreeR.ofQ_mul, ← TreeR.ofQ_mul]

/-- Host test (Claude): the diagonal readout `⟨x, W x⟩ = -3/5` of the five-reflection word on the
depth-0 binary mode. Together with `cnnaMixedBinarySixThreeReadout` (`⟨y, W x⟩ = 4/5`) and energy
preservation this pins `W x = -3/5 x + 4/5 y`. -/
theorem p3eqHost_diag_readout (o : OmegaNode TreeN.zero) :
    let a₀ := a o TreeN.zero
    let d := Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]
    H o (M o []) (r247I o a₀ d r247Three (M o [])) =
      TreeR.ofQ (-((natCast (TreeN.succ (TreeN.succ TreeN.one)) : QStar) *
        inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))) := by
    intro a₀ d
    let X := M o []
    let Z := r247E0 o a₀ d r247L4 r247N4 X
    let M₀ := r247Emid o a₀ d r247L4 r247N4 X
    let O := r247E1 o a₀ d r247L4 r247N4 X
    have hX : omegaHaarCompletion_reminimize o a₀ X = X := p3da_binary_mode_fixed o []
    have hunit : H o X X = 𝟙 := p3da_binary_mode_unit o []
    have hO : O = omegaHaarCompletion_zero o := by
        have hf := r249_ancestor_action o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
            (TreeN.zero_le _) [c] c [] _ (r249_amp_balanced TreeN.zero c)
        have he := r249_eta_eigen o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
            (TreeN.zero_le _) [c,c]
        change omegaHaarAngle o a₀ d (r249Eta o TreeN.zero [c,c]) =
            omegaHaarCompletion_scale o (r249CL TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c])
              (r249Eta o TreeN.zero [c,c]) at he
        rw [cnnaMixedBinarySixAngle] at he
        exact r247C_E1_on_feed o a₀ d r247L4 r247N4 _ X _ hf he
    have hsum : H o X Z + H o X M₀ = 𝟙 := by
        have hz := congrArg (H o X) (r247_E_sum o a₀ d r247L4 r247N4 X)
        change H o X (omegaHaarCompletion_add o Z (omegaHaarCompletion_add o M₀ O)) = H o X X at hz
        rw [hO,omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_add_right,hunit] at hz
        exact hz
    have hZ : H o X Z = 𝟙 + -(H o X M₀) := by
        have hh := congrArg (fun z => z + -(H o X M₀)) hsum
        rw [add_assoc,add_neg_cancel,add_zero] at hh
        exact hh
    have hrec : r247L4 * H o X M₀ = H o X (omegaHaarAngle o a₀ d X) := by
        have he := congrArg (H o X) (r247_A_reconstruct o a₀ d r247L4 r247N4 r247_normalizes_four X)
        change H o X (omegaHaarCompletion_add o (omegaHaarCompletion_scale o r247L4 M₀) O) = _ at he
        rw [hO,omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_scale_right] at he
        exact he
    have hm : H o X M₀ = TreeR.ofQ (inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) : QStar) := by
        have hl : r247L4 ≠ 𝟘 := by
            intro hz
            have hh := r247_normalizes_four
            rw [hz,mul_zero,mul_zero] at hh
            exact TreeR.zero_ne_one hh
        apply TreeR.mul_left_cancel_of_ne hl
        rw [hrec, p3eqHost_self_entry]
        change TreeR.ofQ ((inv (𝟙+𝟙) : QStar) * ((inv (𝟙+𝟙) : QStar) *
            r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) =
            TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one)) *
              TreeR.ofQ (inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) : QStar)
        rw [← TreeR.ofQ_mul]
        apply congrArg TreeR.ofQ
        have hc : r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) =
            (inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) : QStar) := by
            exact of_decide_eq_true (inst := decEqK _ _) rfl
        rw [hc]
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [cnnaMixedBinarySixThreeSpectral o X hX]
    change H o X (omegaHaarCompletion_add o (omegaHaarCompletion_neg o Z)
        (omegaHaarCompletion_add o M₀ O)) = _
    rw [hO,omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_neg_right,hZ,hm,← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add,
        ← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eqHost_self_entry
#print axioms LocalStar.Rootless.p3eqHost_diag_readout
