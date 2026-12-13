import Phase3_0190.GenesisFoilResidualRace

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "F" => TreeR QStar

theorem ff_foil_race_no_double_before_total (w v l r s : F) (hw : w+v = 𝟙)
    (hb : s < l+r) (hl : l ≤ w*s) (hr : r ≤ v*s) : False := by
  have h := TreeR.add_le_add hl hr
  rw [← right_distrib,hw,one_mul] at h
  exact TreeR.not_lt_of_le h hb

theorem ff_foil_race_not_both_below_at_total (w v l r s : F) (hw : w+v = 𝟙)
    (hb : l+r ≤ s) (hl : w*s < l) (hr : v*s < r) : False := by
  have h₁ := TreeR.add_lt_add_right (v*s) hl
  have h₂ := TreeR.add_lt_add_right l hr
  rw [add_comm (v*s) l,add_comm r l] at h₂
  have h := TreeR.lt_trans h₁ h₂
  rw [← right_distrib,hw,one_mul] at h
  exact TreeR.not_lt_of_le hb h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_race_no_double_before_total
#print axioms LocalStar.Rootless.ff_foil_race_not_both_below_at_total
