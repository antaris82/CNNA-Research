import FoilCandidate.FoilSemiclassicalOscillator
import FoilCandidate.FoilChordClock

open Filter Topology LocalStar.Rootless CNNAComparison
namespace CNNA.FoilClassical

noncomputable section

theorem ff_ew_reference_tick_limit (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (chordClock t n : ℝ) * chord n) atTop (𝓝 t) := by
  have hlo : Tendsto (fun n => t-chord n) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub chord_tends_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n => (chord_clock_bracket t ht n).1)
    (fun n => (chord_clock_bracket t ht n).2)

theorem ff_ew_common_rate_limit (m : ℕ → ℕ) (ω : ℝ)
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n : ℕ => ((n : ℝ)+2)/((m n : ℝ)+2)) atTop (𝓝 ω)) :
    Tendsto (fun n : ℕ => (4*adjacentHalfAngle (m n))/chord n) atTop (𝓝 ω) := by
  have ha := adjacent_scaled_angle.comp hm
  have h := ((tendsto_const_nhds (x := (4:ℝ))).mul ha).div chord_scaled (by norm_num)
  rw [mul_one,div_self (by norm_num : (4:ℝ) ≠ 0)] at h
  have hp := h.mul hr
  rw [one_mul] at hp
  refine hp.congr (fun n => ?_)
  dsimp only [Function.comp_apply,Pi.mul_apply,Pi.div_apply]
  have h1 : (n : ℝ)+2 ≠ 0 := by positivity
  have h2 : (m n : ℝ)+2 ≠ 0 := by positivity
  field_simp [(chord_pos n).ne',h1,h2] <;> ring

theorem ff_ew_common_phase_limit (m : ℕ → ℕ) (ω t : ℝ) (ht : 0 ≤ t)
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n : ℕ => ((n : ℝ)+2)/((m n : ℝ)+2)) atTop (𝓝 ω)) :
    Tendsto (fun n : ℕ => -4*(chordClock t n : ℝ)*adjacentHalfAngle (m n))
      atTop (𝓝 (-(t*ω))) := by
  have h := ((ff_ew_reference_tick_limit t ht).mul (ff_ew_common_rate_limit m ω hm hr)).neg
  refine h.congr (fun n => ?_)
  dsimp only [Pi.mul_apply,Pi.div_apply,Pi.neg_apply]
  field_simp [(chord_pos n).ne'] <;> ring

theorem ff_ew_common_clock_actual_read (p : OmegaNode TreeN.zero)
    (m : ℕ → ℕ) (c : ∀ n : ℕ, Child (r248Arity (path (m n))))
    (z : ℂ) (ω t : ℝ) (ht : 0 ≤ t)
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n : ℕ => ((n : ℝ)+2)/((m n : ℝ)+2)) atTop (𝓝 ω)) :
    Tendsto (fun n : ℕ => baseRead p (m n) (2*chordClock t n) (c n) z)
      atTop (𝓝 (oscillatorX z (t*ω))) := by
  have h := ff_ew_common_phase_limit m ω t ht hm hr
  have he := Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul_const Complex.I)
  have hread := (Complex.continuous_re.tendsto _).comp (he.mul_const z)
  simpa only [base_read_exact,adjacentResponse_even_power,oscillatorX,limitFlow] using hread

end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.ff_ew_reference_tick_limit
#print axioms CNNA.FoilClassical.ff_ew_common_rate_limit
#print axioms CNNA.FoilClassical.ff_ew_common_phase_limit
#print axioms CNNA.FoilClassical.ff_ew_common_clock_actual_read
