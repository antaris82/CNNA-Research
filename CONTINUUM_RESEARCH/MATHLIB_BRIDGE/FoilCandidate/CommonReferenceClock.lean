import FoilCandidate.FoilSemiclassicalOscillator
import FoilCandidate.FoilChordClock
-- CL-94 (claim 704097456db549e29fbc608a2f9d1e0a): accepted candidate CommonReferenceClock.lean, body verbatim; integrated as comparison module FoilCandidate.CommonReferenceClock.
-- No import line was renamed (single-file candidate); all other lines are unchanged.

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
  field_simp [(chord_pos n).ne',h1,h2]

theorem ff_ew_common_phase_limit (m : ℕ → ℕ) (ω t : ℝ) (ht : 0 ≤ t)
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n : ℕ => ((n : ℝ)+2)/((m n : ℝ)+2)) atTop (𝓝 ω)) :
    Tendsto (fun n : ℕ => -4*(chordClock t n : ℝ)*adjacentHalfAngle (m n))
      atTop (𝓝 (-(t*ω))) := by
  have h := ((ff_ew_reference_tick_limit t ht).mul (ff_ew_common_rate_limit m ω hm hr)).neg
  refine h.congr (fun n => ?_)
  field_simp [(chord_pos n).ne']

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
  simpa only [base_read_exact,adjacentResponse_even_power,oscillatorX,limitFlow,Function.comp_def] using hread


theorem ff_ew_common_relative_phase (m : ℕ → ℕ) (ω t : ℝ) (ht : 0 ≤ t)
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n : ℕ => ((n : ℝ)+2)/((m n : ℝ)+2)) atTop (𝓝 ω)) :
    Tendsto (fun n : ℕ => -4*(chordClock t n : ℝ)*adjacentHalfAngle (m n) -
      (-4*(chordClock t n : ℝ)*adjacentHalfAngle n))
      atTop (𝓝 ((1-ω)*t)) := by
  have h := (ff_ew_common_phase_limit m ω t ht hm hr).sub (chord_angle_limit t ht)
  rw [show -(t*ω) - (-t) = (1-ω)*t by ring] at h
  exact h

theorem ff_ew_adjacent_index_atTop : Tendsto (fun n : ℕ => n+1) atTop atTop :=
  tendsto_atTop_mono (fun n : ℕ => show n ≤ n+1 by omega) (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop)

theorem ff_ew_adjacent_index_ratio :
    Tendsto (fun n : ℕ => ((n:ℝ)+2)/(((n+1 : ℕ):ℝ)+2)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)+3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hi
  rw [sub_zero] at h
  refine h.congr (fun n => ?_)
  push_cast
  have hn : (n:ℝ)+3 ≠ 0 := by positivity
  have hm : (n:ℝ)+1+2 ≠ 0 := by positivity
  field_simp [hn,hm]
  ring

theorem ff_ew_doubled_index_atTop : Tendsto (fun n : ℕ => 2*n+2) atTop atTop :=
  tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n+2 by omega) (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop)

theorem ff_ew_doubled_index_ratio :
    Tendsto (fun n : ℕ => ((n:ℝ)+2)/(((2*n+2 : ℕ):ℝ)+2))
      atTop (𝓝 ((1:ℝ)/2)) := by
  refine tendsto_const_nhds.congr (fun n => ?_)
  push_cast
  have hm : 2*(n:ℝ)+2+2 ≠ 0 := by positivity
  field_simp [hm]
  ring

theorem ff_ew_adjacent_actual_read (p : OmegaNode TreeN.zero)
    (c : ∀ n : ℕ, Child (r248Arity (path (n+1)))) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => baseRead p (n+1) (2*chordClock t n) (c n) z)
      atTop (𝓝 (oscillatorX z t)) := by
  simpa only [mul_one] using ff_ew_common_clock_actual_read p _ c z 1 t ht
    ff_ew_adjacent_index_atTop ff_ew_adjacent_index_ratio

theorem ff_ew_doubled_actual_read (p : OmegaNode TreeN.zero)
    (c : ∀ n : ℕ, Child (r248Arity (path (2*n+2)))) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => baseRead p (2*n+2) (2*chordClock t n) (c n) z)
      atTop (𝓝 (oscillatorX z (t/2))) := by
  simpa only [div_eq_mul_inv,one_mul] using ff_ew_common_clock_actual_read p _ c z (1/2) t ht
    ff_ew_doubled_index_atTop ff_ew_doubled_index_ratio

end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.ff_ew_reference_tick_limit
#print axioms CNNA.FoilClassical.ff_ew_common_rate_limit
#print axioms CNNA.FoilClassical.ff_ew_common_phase_limit
#print axioms CNNA.FoilClassical.ff_ew_common_clock_actual_read

#print axioms CNNA.FoilClassical.ff_ew_common_relative_phase
#print axioms CNNA.FoilClassical.ff_ew_adjacent_index_atTop
#print axioms CNNA.FoilClassical.ff_ew_adjacent_index_ratio
#print axioms CNNA.FoilClassical.ff_ew_doubled_index_atTop
#print axioms CNNA.FoilClassical.ff_ew_doubled_index_ratio
#print axioms CNNA.FoilClassical.ff_ew_adjacent_actual_read
#print axioms CNNA.FoilClassical.ff_ew_doubled_actual_read
