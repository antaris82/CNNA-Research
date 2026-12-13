import Phase3_0104.MixedWitness



open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "c" => p3daBinaryChild
local notation "H" => omegaHaarCompletion_pair
local notation "Qₙ" => r249Deep
local notation "M" => p3daBinaryMode
local notation "a" => r249Base


theorem p3df_ternDeepDiag (o : OmegaNode TreeN.zero) :
    H o (M o [c]) (omegaHaarAngle o (a o TreeN.zero) (Qₙ o TreeN.zero TreeN.one [c,c,c,c]) (M o [c])) =
      TreeR.ofQ ((inv ((𝟙+𝟙)*(𝟙+𝟙)) : QStar) * ((inv ((𝟙+𝟙)*(𝟙+𝟙)) : QStar) *
        r248CEnergy TreeN.zero TreeN.one)) := by
    have hh := r249_ancestor_matrix_entry o TreeN.zero TreeN.one
        (TreeN.zero_le _) [c,c] [c,c] c c [c] [c] _ _ (r249_amp_balanced TreeN.zero c) (r249_amp_balanced TreeN.zero c) rfl
    change H o (M o [c]) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero TreeN.one [c,c,c,c]) (M o [c])) = _ at hh
    rw [hh]
    have h₂ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [c,c] = (inv ((𝟙+𝟙)*(𝟙+𝟙)) : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [h₂,TreeR.ofQ_mul,TreeR.ofQ_mul]


theorem p3df_ternDeepOff (o : OmegaNode TreeN.zero) :
    H o (M o []) (omegaHaarAngle o (a o TreeN.zero) (Qₙ o TreeN.zero TreeN.one [c,c,c,c]) (M o [c])) =
      TreeR.ofQ ((inv ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))) : QStar) * ((inv ((𝟙+𝟙)*(𝟙+𝟙)) : QStar) *
        r248CEnergy TreeN.zero TreeN.one)) := by
    have hh := r249_ancestor_matrix_entry o TreeN.zero TreeN.one
        (TreeN.zero_le _) [c,c,c] [c,c] c c [] [c] _ _ (r249_amp_balanced TreeN.zero c) (r249_amp_balanced TreeN.zero c) rfl
    change H o (M o []) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero TreeN.one [c,c,c,c]) (M o [c])) = _ at hh
    rw [hh]
    have h₃ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [c,c,c] = (inv ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))) : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    have h₂ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [c,c] = (inv ((𝟙+𝟙)*(𝟙+𝟙)) : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [h₃,h₂,TreeR.ofQ_mul,TreeR.ofQ_mul]


theorem p3df_ternNextMid (o : OmegaNode TreeN.zero) :
    H o (M o [c]) (omegaHaarAngle o (a o TreeN.zero) (Qₙ o TreeN.zero TreeN.one [c,c,c]) (M o [c,c])) =
      TreeR.ofQ ((inv (𝟙+𝟙) : QStar) * ((𝟙 : QStar) * r248CEnergy TreeN.zero TreeN.one)) := by
    have hh := r249_ancestor_matrix_entry o TreeN.zero TreeN.one
        (TreeN.zero_le _) [c] [] c c [c] [c,c] _ _ (r249_amp_balanced TreeN.zero c) (r249_amp_balanced TreeN.zero c) rfl
    change H o (M o [c]) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero TreeN.one [c,c,c]) (M o [c,c])) = _ at hh
    rw [hh]
    have h₁ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [c] = (inv (𝟙+𝟙) : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    have h₀ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [] = (𝟙 : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [h₁,h₀,TreeR.ofQ_mul,TreeR.ofQ_mul]


theorem p3df_ternNextRoot (o : OmegaNode TreeN.zero) :
    H o (M o []) (omegaHaarAngle o (a o TreeN.zero) (Qₙ o TreeN.zero TreeN.one [c,c,c]) (M o [c,c])) =
      TreeR.ofQ ((inv ((𝟙+𝟙)*(𝟙+𝟙)) : QStar) * ((𝟙 : QStar) * r248CEnergy TreeN.zero TreeN.one)) := by
    have hh := r249_ancestor_matrix_entry o TreeN.zero TreeN.one
        (TreeN.zero_le _) [c,c] [] c c [] [c,c] _ _ (r249_amp_balanced TreeN.zero c) (r249_amp_balanced TreeN.zero c) rfl
    change H o (M o []) (omegaHaarAngle o (a o TreeN.zero)
      (Qₙ o TreeN.zero TreeN.one [c,c,c]) (M o [c,c])) = _ at hh
    rw [hh]
    have h₂ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [c,c] = (inv ((𝟙+𝟙)*(𝟙+𝟙)) : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    have h₀ : r249Coeff TreeN.zero (r249Amplitude TreeN.zero c) c [] = (𝟙 : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [h₂,h₀,TreeR.ofQ_mul,TreeR.ofQ_mul]

set_option maxRecDepth 3000 in

theorem p3df_ternCEnergy :
    r248CEnergy TreeN.zero TreeN.one = (inv ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))) : QStar) := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3df_ternDeepDiag
#print axioms LocalStar.Rootless.p3df_ternDeepOff
#print axioms LocalStar.Rootless.p3df_ternCEnergy
#print axioms LocalStar.Rootless.p3df_ternNextMid
#print axioms LocalStar.Rootless.p3df_ternNextRoot
