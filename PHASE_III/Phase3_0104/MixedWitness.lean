import Phase3_0103.BinaryBlockReadout
import Rootless_Global.G564HaarReversibleResponseStep
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder

set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless
open Energy FTree Ground

local notation "c" => p3daBinaryChild
local notation "H" => omegaHaarCompletion_pair
local notation "F" => omegaHaarCompletion_reflection
local notation "Qₙ" => r249Deep
local notation "M" => p3daBinaryMode
local notation "a" => r249Base

theorem cnnaMixedBinaryAncestorEntry (o : OmegaNode TreeN.zero) (d : TreeN) :
    H o (M o [c]) (omegaHaarAngle o (a o TreeN.zero) (Qₙ o TreeN.zero d [c,c]) (M o [])) =
      TreeR.ofQ ((inv (𝟙+𝟙) : QStar) * r248CEnergy TreeN.zero d) := by
    have hh := r249_ancestor_matrix_entry o TreeN.zero d (TreeN.zero_le d)
        [] [c] c c [c] [] _ _ (r249_amp_balanced TreeN.zero c) (r249_amp_balanced TreeN.zero c) rfl
    change H o (M o [c]) (omegaHaarAngle o (a o TreeN.zero) (Qₙ o TreeN.zero d [c,c]) (M o [])) = _ at hh
    rw [hh]
    have h₀ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [] = (𝟙 : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    have h₁ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [c] = (inv (𝟙+𝟙) : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [h₀,h₁,TreeR.ofQ_one,one_mul,TreeR.ofQ_mul]

theorem cnnaMixedBinaryAngleTernaryEntry (o : OmegaNode TreeN.zero) :
    H o (M o [c]) (omegaHaarAngle o (a o TreeN.zero) (Qₙ o TreeN.zero TreeN.one [c,c]) (M o [])) =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) := by
    rw [cnnaMixedBinaryAncestorEntry]
    apply congrArg TreeR.ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem cnnaMixedBinaryReflectTernaryEntry (o : OmegaNode TreeN.zero) :
    H o (M o [c]) (F o (Qₙ o TreeN.zero TreeN.one [c,c]) (M o [])) =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one))) := by
    rw [omegaHaarCompletion_pair_reflection_right,p3da_binary_mode_orth o [c] [] (by intro h; cases h),neg_zero,add_zero]
    have hh := cnnaMixedBinaryAngleTernaryEntry o
    unfold omegaHaarAngle at hh
    rw [p3da_binary_mode_fixed,← omegaHaarCompletion_reminimize_selfAdjoint,p3da_binary_mode_fixed] at hh
    rw [hh,omegaRealTwo_mul_eq_add,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact eps_succ_add (K := QStar) (TreeN.succ (TreeN.succ TreeN.one))

theorem cnnaMixedBinaryPairTernaryEntry (o : OmegaNode TreeN.zero) :
    H o (M o [c])
      (omegaHaarCompletion_responseStep o (a o TreeN.zero) (Qₙ o TreeN.zero TreeN.one [c,c]) (M o [])) =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one))) := by
    unfold omegaHaarCompletion_responseStep
    rw [omegaHaarCompletion_pair_reflection_right,
        ← omegaHaarCompletion_reminimize_selfAdjoint, p3da_binary_mode_fixed,
        omegaRealTwo_mul_eq_add, add_assoc, add_neg_cancel, add_zero]
    exact cnnaMixedBinaryReflectTernaryEntry o

theorem cnnaMixedBinaryEdgeEntry (o : OmegaNode TreeN.zero) (d : TreeN) (w : R248Word TreeN.zero)
    (j : Child (r248Arity TreeN.zero)) :
    H o (M o (j :: w)) (omegaHaarAngle o (a o TreeN.zero) (Qₙ o TreeN.zero d (c :: j :: w)) (M o w)) =
      TreeR.ofQ ((inv (𝟙+𝟙) : QStar) * r249Amplitude TreeN.zero c j.idx * r248CEnergy TreeN.zero d) := by
    have hh := r249_ancestor_matrix_entry o TreeN.zero d (TreeN.zero_le d)
        [] [c] c j (j :: w) w _ _ (r249_amp_balanced TreeN.zero c) (r249_amp_balanced TreeN.zero c) rfl
    change H o (M o (j :: w)) (omegaHaarAngle o (a o TreeN.zero) (Qₙ o TreeN.zero d (c :: j :: w)) (M o w)) = _ at hh
    rw [hh,r249_coeff_nil,r249_amp_selected,r249_coeff_cons,r249_coeff_nil,TreeR.ofQ_one,one_mul,
        ← TreeR.ofQ_mul]
    rfl

theorem cnnaMixedBinarySixAngle :
    r249CL TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c] =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one)) := by
    apply congrArg TreeR.ofQ
    change r249NormSq TreeN.zero (TreeN.succ TreeN.one) *
        r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) = _
    have hn : r249NormSq TreeN.zero (TreeN.succ TreeN.one) =
        (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) : QStar) *
          eps (TreeN.succ TreeN.one) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    have hc : r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) =
        (inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [hn,hc,mul_comm (natCast _) (eps _),mul_assoc]
    rw [mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) _),mul_one]

theorem cnnaMixedBinarySixCommutesBase (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    omegaHaarCompletion_reminimize o (a o TreeN.zero)
      (r247I o (a o TreeN.zero) (Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]) r247Three X) =
    r247I o (a o TreeN.zero) (Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]) r247Three
      (omegaHaarCompletion_reminimize o (a o TreeN.zero) X) := by
    apply r247_three_commutes_P
    intro V
    have hh := r249C_path_poly o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
        (TreeN.zero_le _) c [c] V
    rw [cnnaMixedBinarySixAngle] at hh
    exact hh

theorem cnnaMixedBinarySixThreeSpectral (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (hx : omegaHaarCompletion_reminimize o (a o TreeN.zero) X = X) :
    let a₀ := a o TreeN.zero
    let d := Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]
    r247I o a₀ d r247Three X = omegaHaarCompletion_add o
      (omegaHaarCompletion_neg o (r247E0 o a₀ d r247L4 r247N4 X))
      (omegaHaarCompletion_add o (r247Emid o a₀ d r247L4 r247N4 X) (r247E1 o a₀ d r247L4 r247N4 X)) := by
    intro a₀ d
    have hp : ∀ X : R174Vector o, r228AnglePoly o a₀ d r247L4 X = omegaHaarCompletion_zero o := by
        intro V
        have hh := r249C_path_poly o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
            (TreeN.zero_le _) c [c] V
        rw [cnnaMixedBinarySixAngle] at hh
        exact hh
    let Z := r247E0 o a₀ d r247L4 r247N4 X
    let M₀ := r247Emid o a₀ d r247L4 r247N4 X
    let O := r247E1 o a₀ d r247L4 r247N4 X
    have hz : OmegaHaarAngleMode o a₀ d 𝟘 Z := ⟨r247_quad_fixed o _ _ _ _ _ X hx,
      r247_E_zero_eigen o _ _ _ _ hp r247_normalizes_four X⟩
    have hm : OmegaHaarAngleMode o a₀ d r247L4 M₀ := ⟨r247_quad_fixed o _ _ _ _ _ X hx,
      r247_E_middle_eigen o _ _ _ _ hp X⟩
    have ho : OmegaHaarAngleMode o a₀ d 𝟙 O := ⟨r247_quad_fixed o _ _ _ _ _ X hx,
      r247_E_one_eigen o _ _ _ _ hp X⟩
    have hs : omegaHaarCompletion_add o Z (omegaHaarCompletion_add o M₀ O) = X :=
        r247_E_sum o _ _ _ _ X
    have he := congrArg (r247I o a₀ d r247Three) hs
    change r247I o a₀ d r247Three (omegaHaarCompletion_add o Z (omegaHaarCompletion_add o M₀ O)) = _ at he
    rw [r247_iter_add_vec,r247_iter_add_vec,r247_three_zero_mode o a₀ d Z hz,
        r247_three_quarter_mode o a₀ d M₀ hm,r247_three_one_mode o a₀ d O ho] at he
    exact he.symm

theorem cnnaMixedBinarySixThreeReadout (o : OmegaNode TreeN.zero) :
    let a₀ := a o TreeN.zero
    let d := Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]
    H o (M o [c]) (r247I o a₀ d r247Three (M o [])) =
      TreeR.ofQ ((natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) : QStar) *
        inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))) := by
    intro a₀ d
    let X := M o []
    let Y := M o [c]
    let Z := r247E0 o a₀ d r247L4 r247N4 X
    let M₀ := r247Emid o a₀ d r247L4 r247N4 X
    let O := r247E1 o a₀ d r247L4 r247N4 X
    have hX : omegaHaarCompletion_reminimize o a₀ X = X := p3da_binary_mode_fixed o []
    have hentry : H o Y X = 𝟘 := p3da_binary_mode_orth o [c] [] (by intro h; cases h)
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
    have hsum : H o Y Z + H o Y M₀ = 𝟘 := by
        have hz := congrArg (H o Y) (r247_E_sum o a₀ d r247L4 r247N4 X)
        change H o Y (omegaHaarCompletion_add o Z (omegaHaarCompletion_add o M₀ O)) = H o Y X at hz
        rw [hO,omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_add_right,hentry] at hz
        exact hz
    have hZM : H o Y Z = -(H o Y M₀) := by
        have hh := congrArg (fun z => z + -(H o Y M₀)) hsum
        rw [add_assoc,add_neg_cancel,add_zero,zero_add] at hh
        exact hh
    have hrec : r247L4 * H o Y M₀ = H o Y (omegaHaarAngle o a₀ d X) := by
        have he := congrArg (H o Y) (r247_A_reconstruct o a₀ d r247L4 r247N4 r247_normalizes_four X)
        change H o Y (omegaHaarCompletion_add o (omegaHaarCompletion_scale o r247L4 M₀) O) = _ at he
        rw [hO,omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_scale_right] at he
        exact he
    have hm : H o Y M₀ = TreeR.ofQ ((𝟙+𝟙 : QStar) *
        inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))) := by
        have hl : r247L4 ≠ 𝟘 := by
            intro hz
            have hh := r247_normalizes_four
            rw [hz,mul_zero,mul_zero] at hh
            exact TreeR.zero_ne_one hh
        apply TreeR.mul_left_cancel_of_ne hl
        rw [hrec,cnnaMixedBinaryAncestorEntry]
        change TreeR.ofQ ((inv (𝟙+𝟙) : QStar) * r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) =
            TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one)) *
              TreeR.ofQ ((𝟙+𝟙 : QStar) *
                inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))
        rw [← TreeR.ofQ_mul]
        apply congrArg TreeR.ofQ
        have hc : r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) =
            (inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) : QStar) := by
            exact of_decide_eq_true (inst := decEqK _ _) rfl
        rw [hc,← mul_assoc]
        have hd : eps (K := QStar) (TreeN.succ TreeN.one) * (𝟙+𝟙) = inv (𝟙+𝟙) := by
            exact of_decide_eq_true (inst := decEqK _ _) rfl
        rw [hd]
    rw [cnnaMixedBinarySixThreeSpectral o X hX]
    change H o Y (omegaHaarCompletion_add o (omegaHaarCompletion_neg o Z)
        (omegaHaarCompletion_add o M₀ O)) = _
    rw [hO,omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_neg_right,hZM,neg_neg,hm,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem cnnaMixedBinarySixFiveNoPadding (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (hx : omegaHaarCompletion_reminimize o (a o TreeN.zero) X = X) :
    let a₀ := a o TreeN.zero
    let d := Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]
    F o d (F o a₀ (F o d (F o a₀ (F o d X)))) = r247I o a₀ d r247Three X := by
    intro a₀ d
    let Y := F o d (F o a₀ (F o d (F o a₀ (F o d X))))
    have he : F o a₀ Y = r247I o a₀ d r247Three X := rfl
    have hc := cnnaMixedBinarySixCommutesBase o X
    change omegaHaarCompletion_reminimize o a₀ (r247I o a₀ d r247Three X) =
        r247I o a₀ d r247Three (omegaHaarCompletion_reminimize o a₀ X) at hc
    rw [hx] at hc
    have hh := r234_reflection_fixed o a₀ (r247I o a₀ d r247Three X) hc
    rw [← he, omegaHaarCompletion_reflection_involution] at hh
    exact hh.trans he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaMixedBinaryAncestorEntry
#print axioms LocalStar.Rootless.cnnaMixedBinaryAngleTernaryEntry
#print axioms LocalStar.Rootless.cnnaMixedBinaryReflectTernaryEntry
#print axioms LocalStar.Rootless.cnnaMixedBinaryPairTernaryEntry
#print axioms LocalStar.Rootless.cnnaMixedBinaryEdgeEntry

#print axioms LocalStar.Rootless.cnnaMixedBinarySixAngle
#print axioms LocalStar.Rootless.cnnaMixedBinarySixCommutesBase
#print axioms LocalStar.Rootless.cnnaMixedBinarySixThreeSpectral
#print axioms LocalStar.Rootless.cnnaMixedBinarySixThreeReadout
#print axioms LocalStar.Rootless.cnnaMixedBinarySixFiveNoPadding

