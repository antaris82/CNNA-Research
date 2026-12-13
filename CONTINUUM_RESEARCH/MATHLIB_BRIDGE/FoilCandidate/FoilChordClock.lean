import FoilCandidate.FoilFlowBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Filter Topology
namespace CNNA.FoilClassical

noncomputable def chord (n : ℕ) : ℝ :=
  4 * (Real.sqrt (1-adjacentLambda n) * adjacentRoot n)

private theorem root_pos (n : ℕ) : 0 < adjacentRoot n := by
  unfold adjacentRoot adjacentR
  apply mul_pos (Real.sqrt_pos.mpr _) (by positivity)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private theorem lambda_lt_one (n : ℕ) : adjacentLambda n < 1 := by
  unfold adjacentLambda
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (n:ℝ))]

theorem chord_pos (n : ℕ) : 0 < chord n := by
  unfold chord
  exact mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr (lambda_lt_one n))) (root_pos n))

theorem chord_norm (n : ℕ) : ‖adjacentResponse n ^ 2 - 1‖ = chord n := by
  have he := adjacentResponse_even_power n 1
  norm_num at he
  rw [he,show -(4 * (↑(adjacentHalfAngle n):ℂ) * Complex.I) =
    Complex.I * (↑(-4 * adjacentHalfAngle n):ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show -4 * adjacentHalfAngle n / 2 = -(2*adjacentHalfAngle n) by ring,
    Real.sin_neg,Real.sin_two_mul]
  have hs : Real.sin (adjacentHalfAngle n) = adjacentRoot n :=
    Real.sin_arcsin (by linarith [root_pos n]) (adjacentRoot_le_one n)
  have hc : Real.cos (adjacentHalfAngle n) = Real.sqrt (1-adjacentLambda n) := by
    rw [adjacentHalfAngle,Real.cos_arcsin,adjacentRoot_sq]
  rw [hs,hc,Real.norm_eq_abs]
  rw [show 2 * -(2*adjacentRoot n*Real.sqrt (1-adjacentLambda n)) = -chord n by unfold chord; ring,
    abs_neg,abs_of_pos (chord_pos n)]

private theorem inv_arity_zero : Tendsto adjacentR atTop (𝓝 0) := by
  unfold adjacentR
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

private theorem root_factors (n : ℕ) :
    ((n:ℝ)+2) * adjacentRoot n = Real.sqrt (1-adjacentR n) := by
  unfold adjacentRoot adjacentR
  field_simp

theorem chord_scaled : Tendsto (fun n : ℕ => ((n:ℝ)+2)*chord n) atTop (𝓝 4) := by
  have hh : Tendsto (fun n => Real.sqrt (1-adjacentR n)) atTop (𝓝 1) := by
    simpa only [sub_zero,Real.sqrt_one] using ((tendsto_const_nhds (x := (1:ℝ))).sub inv_arity_zero).sqrt
  have hr : Tendsto adjacentRoot atTop (𝓝 0) := by
    unfold adjacentRoot
    simpa only [mul_zero] using hh.mul inv_arity_zero
  have hl : Tendsto adjacentLambda atTop (𝓝 0) := by
    have h := hr.pow 2
    simpa only [adjacentRoot_sq,zero_pow (by decide : (2:ℕ) ≠ 0)] using h
  have hd : Tendsto (fun n => Real.sqrt (1-adjacentLambda n)) atTop (𝓝 1) := by
    simpa only [sub_zero,Real.sqrt_one] using ((tendsto_const_nhds (x := (1:ℝ))).sub hl).sqrt
  have h := ((tendsto_const_nhds (x := (4:ℝ))).mul hd).mul hh
  rw [mul_one,mul_one] at h
  refine h.congr (fun n => ?_)
  rw [← root_factors n,chord]
  ring

theorem chord_tends_zero : Tendsto chord atTop (𝓝 0) := by
  have h := chord_scaled.mul inv_arity_zero
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  unfold adjacentR
  field_simp

noncomputable def chordClock (t : ℝ) (n : ℕ) : ℕ := ⌊t/chord n⌋₊

theorem chord_clock_bracket (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    t-chord n ≤ (chordClock t n:ℝ)*chord n ∧ (chordClock t n:ℝ)*chord n ≤ t := by
  have hp := chord_pos n
  have h1 := Nat.lt_floor_add_one (t/chord n)
  have h2 := Nat.floor_le (div_nonneg ht hp.le)
  unfold chordClock
  constructor
  · have hh := (div_lt_iff₀ hp).mp h1
    rw [add_mul,one_mul] at hh
    linarith
  · exact (le_div_iff₀ hp).mp h2

theorem chord_angle_ratio : Tendsto (fun n => (4*adjacentHalfAngle n)/chord n) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (4:ℝ))).mul adjacent_scaled_angle).div chord_scaled (by norm_num)
  rw [mul_one,div_self (by norm_num : (4:ℝ) ≠ 0)] at h
  refine h.congr (fun n => ?_)
  dsimp only [Pi.div_apply]
  have hp : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp [(chord_pos n).ne',hp]

theorem chord_angle_limit (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => -4*(chordClock t n:ℝ)*adjacentHalfAngle n) atTop (𝓝 (-t)) := by
  have h₀ : Tendsto (fun n => t-chord n) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub chord_tends_zero
  have hm : Tendsto (fun n => (chordClock t n:ℝ)*chord n) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h₀ tendsto_const_nhds
      (fun n => (chord_clock_bracket t ht n).1) (fun n => (chord_clock_bracket t ht n).2)
  have h := (hm.mul chord_angle_ratio).neg
  rw [mul_one] at h
  refine h.congr (fun n => ?_)
  field_simp [(chord_pos n).ne']

theorem chord_clock_error (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    |4*(chordClock t n:ℝ)*adjacentHalfAngle n - t| ≤
      chord n + t*|(4*adjacentHalfAngle n)/chord n-1| := by
  let m := (chordClock t n:ℝ)*chord n
  let k := (4*adjacentHalfAngle n)/chord n
  have he : 4*(chordClock t n:ℝ)*adjacentHalfAngle n - t = m*(k-1)+(m-t) := by
    unfold m k
    field_simp [(chord_pos n).ne']; ring
  have hm : 0 ≤ m := mul_nonneg (by positivity) (chord_pos n).le
  have hb := chord_clock_bracket t ht n
  have h₁ : |m-t| ≤ chord n := by
    rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
    linarith [hb.1]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hm,add_comm]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))

theorem chord_clock_flow (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => adjacentResponse n ^ (2*chordClock t n)) atTop
      (𝓝 (Complex.exp ((↑(-t):ℂ)*Complex.I))) := by
  simp only [adjacentResponse_even_power]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (chord_angle_limit t ht)).mul_const Complex.I)

open LocalStar.Rootless CNNAComparison

local notation "N" => OmegaNode TreeN.zero

theorem actual_chord_calibration (p : N) (b : TreeN) (c : Child (r248Arity b))
    (n : ℕ) (d : Child (r248Arity (path n))) (z : ℂ) :
    realValue (r73HaarSqDist p (transported p b c n 2 d z) (chartValue p b c z)) =
      chord n ^ 2 * Complex.normSq z := by
  rw [transported_eq,chart_value_distance,observed_exact]
  rw [show adjacentResponse n ^ 2 * z - z = (adjacentResponse n ^ 2 - 1)*z by rw [sub_mul,one_mul],
    Complex.normSq_mul,← Complex.sq_norm,chord_norm]

theorem actual_chord_clock_limit (p : N) (b : TreeN) (c : Child (r248Arity b))
    (d : ∀ n : ℕ, Child (r248Arity (path n))) (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    Tendsto (fun n => realValue (r73HaarSqDist p
       (transported p b c n (2*chordClock t n) (d n) z)
       (chartValue p b c (limitFlow t z)))) atTop (𝓝 0) := by
  let w := limitFlow t z
  have hh : Tendsto (fun n => observed p n (2*chordClock t n) (d n) z) atTop (𝓝 w) := by
    simp only [observed_exact, w, limitFlow]
    exact (chord_clock_flow t ht).mul_const z
  have hh' := hh.sub_const w
  rw [sub_self] at hh'
  have hx := Complex.continuous_normSq.continuousAt.tendsto.comp hh'
  rw [Complex.normSq_zero] at hx
  change Tendsto (fun n => Complex.normSq (observed p n (2*chordClock t n) (d n) z - w)) atTop (𝓝 0) at hx
  simpa only [transported_eq,chart_value_distance,w] using hx

theorem bounded_time_angle_certificate (T : ℝ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) :
    |4*(chordClock t n:ℝ)*adjacentHalfAngle n - t| ≤
      chord n + T*|(4*adjacentHalfAngle n)/chord n-1| := by
  exact (chord_clock_error t ht n).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hT (abs_nonneg _)))

end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.chord_norm
#print axioms CNNA.FoilClassical.chord_scaled
#print axioms CNNA.FoilClassical.chord_clock_bracket
#print axioms CNNA.FoilClassical.chord_angle_ratio
#print axioms CNNA.FoilClassical.chord_clock_error
#print axioms CNNA.FoilClassical.chord_clock_flow
#print axioms CNNA.FoilClassical.actual_chord_calibration
#print axioms CNNA.FoilClassical.actual_chord_clock_limit
#print axioms CNNA.FoilClassical.bounded_time_angle_certificate
