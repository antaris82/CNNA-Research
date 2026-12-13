import FoilCandidate.FoilChordClock

/-! Claude host probe (3.0200d review): explicit rate for the existing chord-clock certificate.
p = n+2. Classical comparison scope (Mathlib). Not a native result. -/

open Real
namespace CNNA.FoilClassical

theorem probe_lambda_le (n : ℕ) : adjacentLambda n ≤ 1/((n:ℝ)+2)^2 := by
  have hP : (0:ℝ) < (n:ℝ)+2 := by positivity
  unfold adjacentLambda
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((n:ℝ)+2)]

theorem probe_lambda_nonneg (n : ℕ) : 0 ≤ adjacentLambda n := by
  unfold adjacentLambda; positivity

theorem probe_lambda_le_quarter (n : ℕ) : adjacentLambda n ≤ 1/4 := by
  have h := probe_lambda_le n
  have hP : (2:ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have : 1/((n:ℝ)+2)^2 ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

theorem probe_root_pos (n : ℕ) : 0 < adjacentRoot n := by
  have h := chord_pos n
  unfold chord at h
  have hs : 0 ≤ Real.sqrt (1 - adjacentLambda n) := Real.sqrt_nonneg _
  by_contra hr
  have hr' := not_lt.mp hr
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hs hr']

theorem probe_root_le (n : ℕ) : adjacentRoot n ≤ 1/((n:ℝ)+2) := by
  have hP : (0:ℝ) < (n:ℝ)+2 := by positivity
  have h2 : adjacentRoot n ^ 2 ≤ (1/((n:ℝ)+2))^2 := by
    rw [adjacentRoot_sq, div_pow, one_pow]; exact probe_lambda_le n
  exact (pow_le_pow_iff_left₀ (probe_root_pos n).le (by positivity) (by norm_num)).mp h2

/-- Explicit sandwich for the half angle: r ≤ arcsin r ≤ r / √(1-λ). -/
theorem probe_angle_sandwich (n : ℕ) :
    adjacentRoot n ≤ adjacentHalfAngle n ∧
      adjacentHalfAngle n ≤ adjacentRoot n / Real.sqrt (1 - adjacentLambda n) := by
  have hr := probe_root_pos n
  have hr1 : adjacentRoot n < 1 := by
    have := probe_root_le n
    have : 1/((n:ℝ)+2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have ha0 : 0 ≤ adjacentHalfAngle n := Real.arcsin_nonneg.mpr hr.le
  refine ⟨?_, ?_⟩
  · have := Real.sin_le ha0
    unfold adjacentHalfAngle at this ⊢
    rwa [Real.sin_arcsin (by linarith) hr1.le] at this
  · have hlt : adjacentHalfAngle n < π/2 := Real.arcsin_lt_pi_div_two.mpr hr1
    have := Real.le_tan ha0 hlt
    unfold adjacentHalfAngle at this hlt ⊢
    rwa [Real.tan_arcsin, adjacentRoot_sq] at this

/-- Rate of the chord/angle ratio: 0 ≤ 4α/τ - 1 ≤ λ/(1-λ) ≤ 4/(3p²). -/
theorem probe_ratio_rate (n : ℕ) :
    0 ≤ (4*adjacentHalfAngle n)/chord n - 1 ∧
      (4*adjacentHalfAngle n)/chord n - 1 ≤ 4/(3*((n:ℝ)+2)^2) := by
  have hr := probe_root_pos n
  have hl0 := probe_lambda_nonneg n
  have hlq := probe_lambda_le_quarter n
  have hs : 0 < Real.sqrt (1 - adjacentLambda n) := Real.sqrt_pos.mpr (by linarith)
  have hs1 : Real.sqrt (1 - adjacentLambda n) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hss : Real.sqrt (1 - adjacentLambda n) ^ 2 = 1 - adjacentLambda n := Real.sq_sqrt (by linarith)
  obtain ⟨hlo, hhi⟩ := probe_angle_sandwich n
  have hc : chord n = 4 * (Real.sqrt (1 - adjacentLambda n) * adjacentRoot n) := rfl
  have hden : 0 < Real.sqrt (1 - adjacentLambda n) * adjacentRoot n := mul_pos hs hr
  have hq : (4*adjacentHalfAngle n)/chord n = adjacentHalfAngle n / (Real.sqrt (1 - adjacentLambda n) * adjacentRoot n) := by
    rw [hc]; field_simp
  rw [hq]
  constructor
  · rw [sub_nonneg, le_div_iff₀ hden, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hs1 hr.le]
  · -- α/(s r) ≤ 1/s² = 1/(1-λ); then 1/(1-λ) - 1 = λ/(1-λ) ≤ 4/(3p²)
    have hup : adjacentHalfAngle n / (Real.sqrt (1 - adjacentLambda n) * adjacentRoot n) ≤ 1/(1 - adjacentLambda n) := by
      rw [div_le_div_iff₀ hden (by linarith), one_mul]
      have h1 := (le_div_iff₀ hs).mp hhi
      nlinarith [mul_le_mul_of_nonneg_right h1 hs.le, hss]
    have hl := probe_lambda_le n
    have hP : (0:ℝ) < (n:ℝ)+2 := by positivity
    have hfin : 1/(1 - adjacentLambda n) - 1 ≤ 4/(3*((n:ℝ)+2)^2) := by
      have e : 1/(1 - adjacentLambda n) - 1 = adjacentLambda n/(1 - adjacentLambda n) := by
        field_simp [show (1 - adjacentLambda n) ≠ 0 by linarith]; ring
      rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
      have : adjacentLambda n * ((n:ℝ)+2)^2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hl (sq_nonneg ((n:ℝ)+2))
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    linarith

theorem probe_chord_le (n : ℕ) : chord n ≤ 4/((n:ℝ)+2) := by
  have hs1 : Real.sqrt (1 - adjacentLambda n) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [probe_lambda_nonneg n])
  have hr := probe_root_pos n
  have hrl := probe_root_le n
  have hc : chord n = 4 * (Real.sqrt (1 - adjacentLambda n) * adjacentRoot n) := rfl
  rw [hc]
  have : Real.sqrt (1 - adjacentLambda n) * adjacentRoot n ≤ adjacentRoot n := by
    nlinarith [mul_le_mul_of_nonneg_right hs1 hr.le]
  calc 4 * (Real.sqrt (1 - adjacentLambda n) * adjacentRoot n) ≤ 4 * adjacentRoot n := by linarith
    _ ≤ 4 * (1/((n:ℝ)+2)) := by linarith
    _ = 4/((n:ℝ)+2) := by ring

/-- Explicit bounded-time phase error of the chord clock: |4 m α - t| ≤ 4/p + 4T/(3p²). -/
theorem probe_chord_clock_explicit (T : ℝ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) :
    |4*(chordClock t n:ℝ)*adjacentHalfAngle n - t| ≤
      4/((n:ℝ)+2) + 4*T/(3*((n:ℝ)+2)^2) := by
  have h := bounded_time_angle_certificate T n t ht hT
  obtain ⟨h0, h1⟩ := probe_ratio_rate n
  rw [abs_of_nonneg h0] at h
  have hT0 : 0 ≤ T := le_trans ht hT
  have hc := probe_chord_le n
  have : T * ((4*adjacentHalfAngle n)/chord n - 1) ≤ T * (4/(3*((n:ℝ)+2)^2)) :=
    mul_le_mul_of_nonneg_left h1 hT0
  have e : T * (4/(3*((n:ℝ)+2)^2)) = 4*T/(3*((n:ℝ)+2)^2) := by ring
  linarith

end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.probe_ratio_rate
#print axioms CNNA.FoilClassical.probe_chord_clock_explicit
