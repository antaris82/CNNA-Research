import Phase3_0095.WaveChartBridge
import Foundation.ListSums

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

def p3ctModeEnergy (rate : QStar) (z : QStar × QStar) : QStar :=
  z.2*z.2 + rate*(z.1*z.1)

def p3ctModeDifference (a b : QStar × QStar) : QStar × QStar :=
  (a.1 + -b.1, a.2 + -b.2)

def p3ctWaveIterate (k rate : QStar) : TreeN → (QStar × QStar) → QStar × QStar
  | [], z => z
  | _::n, z => cnnaWaveMode k rate (p3ctWaveIterate k rate n z).1 (p3ctWaveIterate k rate n z).2

theorem p3ct_wave_iterate_energy (k rate : QStar) (h : 𝟙+k*k*rate ≠ 𝟘)
    (n : TreeN) (z : QStar × QStar) :
    p3ctModeEnergy rate (p3ctWaveIterate k rate n z) = p3ctModeEnergy rate z := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    change p3ctModeEnergy rate (cnnaWaveMode k rate (p3ctWaveIterate k rate n z).1 (p3ctWaveIterate k rate n z).2) = _
    calc
      _ = p3ctModeEnergy rate (p3ctWaveIterate k rate n z) :=
        cnnaWaveMode_energy k rate _ _ h
      _ = _ := ih

theorem p3ct_mode_difference_zero (rate : QStar) (z : QStar × QStar) :
    p3ctModeEnergy rate (p3ctModeDifference z (𝟘,𝟘)) = p3ctModeEnergy rate z := by
  unfold p3ctModeEnergy p3ctModeDifference
  simp only [neg_zero,add_zero]

def p3ctFiniteWave {α : Type} (k : QStar) (n : TreeN) (rate : α → QStar)
    (z : α → QStar × QStar) (i : α) : QStar × QStar :=
  p3ctWaveIterate k (rate i) n (z i)

def p3ctMaskedWave {α : Type} (keep : α → Bool) (z : α → QStar × QStar)
    (i : α) : QStar × QStar := if keep i then z i else (𝟘,𝟘)

theorem p3ct_finite_wave_budget {α : Type} (I : List α) (weight rate : α → QStar)
    (keep : α → Bool) (k l : QStar) (m n : TreeN) (z : α → QStar × QStar)
    (hf : ∀ i, InL i I → 𝟙+l*l*rate i ≠ 𝟘) :
    let fine := p3ctFiniteWave l n rate z
    let coarse := p3ctFiniteWave k m rate z
    sumL I (fun i => weight i * p3ctModeEnergy (rate i)
      (p3ctModeDifference (fine i) (p3ctMaskedWave keep coarse i))) =
    sumL I (fun i => if keep i then 𝟘 else weight i * p3ctModeEnergy (rate i) (z i)) +
    sumL I (fun i => if keep i then weight i * p3ctModeEnergy (rate i)
      (p3ctModeDifference (fine i) (coarse i)) else 𝟘) := by
  dsimp only
  rw [← sumL_add]
  apply sumL_congr
  intro i hi
  unfold p3ctMaskedWave
  cases keep i with
  | false =>
    change weight i * p3ctModeEnergy (rate i) (p3ctModeDifference (p3ctFiniteWave l n rate z i) (𝟘,𝟘)) =
      weight i * p3ctModeEnergy (rate i) (z i) + 𝟘
    rw [p3ct_mode_difference_zero,add_zero]
    unfold p3ctFiniteWave
    rw [p3ct_wave_iterate_energy l (rate i) (hf i hi)]
  | true =>
    change weight i * p3ctModeEnergy (rate i) (p3ctModeDifference (p3ctFiniteWave l n rate z i) (p3ctFiniteWave k m rate z i)) =
      𝟘 + weight i * p3ctModeEnergy (rate i) (p3ctModeDifference (p3ctFiniteWave l n rate z i) (p3ctFiniteWave k m rate z i))
    rw [zero_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ctModeEnergy
#print axioms LocalStar.Rootless.p3ctModeDifference
#print axioms LocalStar.Rootless.p3ctWaveIterate
#print axioms LocalStar.Rootless.p3ct_wave_iterate_energy
#print axioms LocalStar.Rootless.p3ct_mode_difference_zero
#print axioms LocalStar.Rootless.p3ctFiniteWave
#print axioms LocalStar.Rootless.p3ctMaskedWave
#print axioms LocalStar.Rootless.p3ct_finite_wave_budget
