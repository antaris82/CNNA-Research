import Phase3_0095.WaveChartBridge
import Phase3_0093.WaveClosedDifference

open CSR CRing TField TOField
namespace LocalStar.Rootless

theorem p3cs_cayley_gap_closed (u v : QStar) :
    let x := cnnaCayleyCos (u*u) + -cnnaCayleyCos (v*v)
    let y := cnnaCayleySin u + -cnnaCayleySin v
    (𝟙+u*u)*(𝟙+v*v)*(x*x+y*y) = ((𝟙+𝟙)*(𝟙+𝟙))*((u + -v)*(u + -v)) := by
  have hn (a : QStar) : 𝟙+a*a ≠ 𝟘 :=
    ne_zero_of_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_self_nonneg a)))
  have hu : 𝟙+u*u*(𝟙 : QStar) ≠ 𝟘 := by rw [mul_one]; exact hn u
  have hv : 𝟙+v*v*(𝟙 : QStar) ≠ 𝟘 := by rw [mul_one]; exact hn v
  have h := p3cq_wave_difference_factor u v 𝟙 hu hv
  dsimp only [cnnaWaveA,cnnaWaveB] at h
  simp only [mul_one,one_mul] at h
  exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cs_cayley_gap_closed
