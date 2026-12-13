import Phase3_0092.WaveCore

open CSR CRing TField TOField
namespace LocalStar.Rootless
open PolyId

private def kP : PE := PE.var TreeN.zero
private def lP : PE := PE.var TreeN.one
private theorem angleProductCert :
    polyCheck (kP*kP*(lP*(PE.one + -lP))) ((kP*lP)*(kP + -(kP*lP))) = true := by decide +kernel
private theorem denCert : polyCheck (PE.one + (kP + -PE.one)) kP = true := by decide +kernel
private theorem numCert : polyCheck (PE.one + -(kP + -PE.one)) ((PE.one+PE.one)+ -kP) = true := by decide +kernel

private theorem angleProduct (k l : QStar) (hk : k*l = 𝟙) :
    k*k*(l*(𝟙 + -l)) = k + -𝟙 := by
  have h : k*k*(l*(𝟙 + -l)) = (k*l)*(k + -(k*l)) :=
    polyCheck_sound (lookup [k,l]) angleProductCert
  rw [hk,one_mul] at h
  exact h

theorem ff_foil_angle_cayley_den (k l : QStar) (hk : k*l = 𝟙) :
    𝟙+k*k*(l*(𝟙 + -l)) = k := by
  rw [angleProduct k l hk]
  exact polyCheck_sound (lookup [k]) denCert

theorem ff_foil_angle_cayley_coefficients (k l : QStar) (hk : k*l = 𝟙) :
    cnnaWaveA k (l*(𝟙 + -l)) = (l+l)+ -𝟙 ∧
    cnnaWaveB k (l*(𝟙 + -l)) = 𝟙+𝟙 := by
  have hkn : k ≠ 𝟘 := by
    intro h
    rw [h,zero_mul] at hk
    exact zero_ne_one hk
  have hd := ff_foil_angle_cayley_den k l hk
  have hn : 𝟙 + -(k*k*(l*(𝟙 + -l))) = (𝟙+𝟙)+ -k := by
    rw [angleProduct k l hk]
    exact polyCheck_sound (lookup [k]) numCert
  have hm : k*((l+l)+ -𝟙) = (𝟙+𝟙)+ -k := by
    rw [left_distrib,mul_neg,mul_one,left_distrib,hk]
  constructor
  · unfold cnnaWaveA
    rw [hn,hd,← hm,mul_comm k ((l+l)+ -𝟙),mul_assoc,TField.mul_inv_cancel' hkn,mul_one]
  · unfold cnnaWaveB
    rw [hd,right_distrib,TField.mul_inv_cancel' hkn]

theorem ff_foil_angle_wave_step (k l x p : QStar) (hk : k*l = 𝟙) :
    cnnaWaveMode k (l*(𝟙 + -l)) x p =
      (((l+l)+ -𝟙)*x+(𝟙+𝟙)*p, ((l+l)+ -𝟙)*p + -(l*(𝟙 + -l)*(𝟙+𝟙)*x)) := by
  have h := ff_foil_angle_cayley_coefficients k l hk
  simp only [cnnaWaveMode,h.1,h.2]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_angle_cayley_den
#print axioms LocalStar.Rootless.ff_foil_angle_cayley_coefficients
#print axioms LocalStar.Rootless.ff_foil_angle_wave_step
