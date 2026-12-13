import Phase3_0104.MixedWitness



open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "c" => p3daBinaryChild
local notation "H" => omegaHaarCompletion_pair
local notation "Qₙ" => r249Deep
local notation "M" => p3daBinaryMode
local notation "a" => r249Base

theorem p3dc_six_diag_root (o : OmegaNode TreeN.zero) :
    H o (M o []) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]) (M o [])) =
      TreeR.ofQ ((inv (𝟙+𝟙) : QStar) * ((inv (𝟙+𝟙) : QStar) *
        r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) := by
    have hh := r249_ancestor_matrix_entry o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
        (TreeN.zero_le _) [c] [c] c c [] [] _ _ (r249_amp_balanced TreeN.zero c) (r249_amp_balanced TreeN.zero c) rfl
    change H o (M o []) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]) (M o [])) = _ at hh
    rw [hh]
    have h₁ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [c] = (inv (𝟙+𝟙) : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [h₁,TreeR.ofQ_mul,TreeR.ofQ_mul]

theorem p3dc_six_diag_child (o : OmegaNode TreeN.zero) :
    H o (M o [c]) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]) (M o [c])) =
      TreeR.ofQ (r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) := by
    have hh := r249_ancestor_matrix_entry o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
        (TreeN.zero_le _) [] [] c c [c] [c] _ _ (r249_amp_balanced TreeN.zero c) (r249_amp_balanced TreeN.zero c) rfl
    change H o (M o [c]) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [c,c]) (M o [c])) = _ at hh
    rw [hh]
    have h₀ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [] = (𝟙 : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [h₀,TreeR.ofQ_one,one_mul,one_mul]

set_option maxRecDepth 3000 in

theorem p3dc_six_c_energy :
    r248CEnergy TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) =
      (inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) : QStar) := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dc_six_diag_root
#print axioms LocalStar.Rootless.p3dc_six_diag_child
#print axioms LocalStar.Rootless.p3dc_six_c_energy
