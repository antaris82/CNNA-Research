import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

open Filter Topology
namespace CNNA.FoilClassical

noncomputable def adjacentR (n : ℕ) : ℝ := ((n:ℝ)+2)⁻¹
noncomputable def adjacentRoot (n : ℕ) : ℝ := Real.sqrt (1-adjacentR n) * adjacentR n
noncomputable def adjacentHalfAngle (n : ℕ) : ℝ := Real.arcsin (adjacentRoot n)
noncomputable def adjacentLambda (n : ℕ) : ℝ := ((n:ℝ)+1) / ((n:ℝ)+2)^3

theorem adjacentRoot_sq (n : ℕ) : adjacentRoot n ^ 2 = adjacentLambda n := by
  have hp : (0:ℝ)<(n:ℝ)+2 := by positivity
  have hge : 0 ≤ 1 - ((n:ℝ)+2)⁻¹ := by
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  unfold adjacentRoot adjacentR adjacentLambda
  rw [mul_pow,Real.sq_sqrt hge]
  field_simp
  ring

private theorem adjacentRoot_pos (n : ℕ) : 0 < adjacentRoot n := by
  have hp : (0:ℝ)<(n:ℝ)+2 := by positivity
  unfold adjacentRoot adjacentR
  have h : 0 < 1 - ((n:ℝ)+2)⁻¹ := by
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  exact mul_pos (Real.sqrt_pos.mpr h) (inv_pos.mpr hp)

theorem adjacentRoot_le_one (n : ℕ) : adjacentRoot n ≤ 1 := by
  have hp : (0:ℝ)<(n:ℝ)+2 := by positivity
  have hle : adjacentLambda n ≤ 1 := by
    unfold adjacentLambda
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (n:ℝ))]
  nlinarith [adjacentRoot_sq n]

private theorem adjacent_r_zero : Tendsto adjacentR atTop (𝓝 0) := by
  unfold adjacentR
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

private theorem adjacent_sqrt_one : Tendsto (fun n => Real.sqrt (1 - adjacentR n)) atTop (𝓝 1) := by
  simpa only [sub_zero, Real.sqrt_one] using ((tendsto_const_nhds (x := (1:ℝ))).sub adjacent_r_zero).sqrt

private theorem adjacent_root_zero : Tendsto adjacentRoot atTop (𝓝 0) := by
  unfold adjacentRoot
  simpa only [mul_zero] using adjacent_sqrt_one.mul adjacent_r_zero

private theorem arcsin_ratio_one : Tendsto (fun x : ℝ => Real.arcsin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have hh : HasDerivAt Real.arcsin 1 0 := by simpa using h
  simpa [div_eq_inv_mul] using hh.tendsto_slope_zero

theorem adjacent_scaled_angle : Tendsto (fun n : ℕ => ((n:ℝ)+2)*adjacentHalfAngle n) atTop (𝓝 1) := by
  have hp : Tendsto adjacentRoot atTop (𝓝[≠] 0) := by
    refine tendsto_inf.mpr ⟨adjacent_root_zero, ?_⟩
    exact tendsto_principal.mpr (Eventually.of_forall (fun n => (adjacentRoot_pos n).ne'))
  have h := (arcsin_ratio_one.comp hp).mul adjacent_sqrt_one
  rw [one_mul] at h
  refine h.congr (fun n => ?_)
  dsimp only [Function.comp_apply,adjacentHalfAngle]
  have hc : ((n:ℝ)+2)*adjacentRoot n = Real.sqrt (1-adjacentR n) := by
    unfold adjacentRoot adjacentR
    field_simp
  rw [← hc]
  field_simp [ne_of_gt (adjacentRoot_pos n)]

noncomputable def clock (t : ℝ) (n : ℕ) : ℕ := ⌊((n:ℝ)+2)*(t/4)⌋₊

theorem clock_scaled (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => (clock t n:ℝ)/((n:ℝ)+2)) atTop (𝓝 (t/4)) := by
  have hlo : Tendsto (fun n => t/4 - adjacentR n) atTop (𝓝 (t/4)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub adjacent_r_zero
  have hhi : Tendsto (fun _ : ℕ => t/4) atTop (𝓝 (t/4)) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro n
    have hp : (0:ℝ)<(n:ℝ)+2 := by positivity
    apply (le_div_iff₀ hp).mpr
    have h := (Nat.lt_floor_add_one (((n:ℝ)+2)*(t/4))).le
    change ((n:ℝ)+2)*(t/4) ≤ (clock t n:ℝ)+1 at h
    unfold adjacentR
    rw [sub_mul,inv_mul_cancel₀ hp.ne']
    linarith
  · intro n
    apply (div_le_iff₀ (by positivity)).mpr
    unfold clock
    simpa only [mul_comm] using Nat.floor_le (show 0 ≤ ((n:ℝ)+2)*(t/4) by positivity)

theorem angle_clock_limit (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => -4*(clock t n:ℝ)*adjacentHalfAngle n) atTop (𝓝 (-t)) := by
  have h := ((tendsto_const_nhds (x := (-4:ℝ))).mul (clock_scaled t ht)).mul adjacent_scaled_angle
  rw [mul_one,show (-4:ℝ)*(t/4) = -t by ring] at h
  refine h.congr (fun n => ?_)
  field_simp

noncomputable def adjacentResponse (n : ℕ) : ℂ :=
  ((2*adjacentLambda n-1 : ℝ):ℂ) + ((2*Real.sqrt ((1-adjacentLambda n)*adjacentLambda n) : ℝ):ℂ)*Complex.I

theorem adjacentResponse_phase (n : ℕ) :
    adjacentResponse n = Complex.exp (((Real.pi - 2*adjacentHalfAngle n : ℝ):ℂ)*Complex.I) := by
  have hx := adjacentRoot_pos n
  have hx' := adjacentRoot_le_one n
  have hs : Real.sin (adjacentHalfAngle n) = adjacentRoot n :=
    Real.sin_arcsin (by linarith) hx'
  have hc : Real.cos (adjacentHalfAngle n) = Real.sqrt (1 - adjacentLambda n) := by
    rw [adjacentHalfAngle,Real.cos_arcsin,adjacentRoot_sq]
  have he : Real.sqrt ((1-adjacentLambda n)*adjacentLambda n) =
      Real.sqrt (1-adjacentLambda n)*adjacentRoot n := by
    have hh : 0 ≤ 1-adjacentLambda n := by nlinarith [adjacentRoot_sq n]
    rw [Real.sqrt_mul hh,← adjacentRoot_sq,Real.sqrt_sq hx.le]
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  unfold adjacentResponse
  rw [Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_two_mul',Real.sin_two_mul,hs,hc,adjacentRoot_sq,he,
    Real.sq_sqrt (by nlinarith [adjacentRoot_sq n] : 0 ≤ 1 - adjacentLambda n)]
  push_cast
  ring

theorem adjacentResponse_even_power (n m : ℕ) :
    adjacentResponse n ^ (2*m) =
      Complex.exp (((-4*(m:ℝ)*adjacentHalfAngle n : ℝ):ℂ)*Complex.I) := by
  rw [adjacentResponse_phase,← Complex.exp_nat_mul]
  have h : (↑(2*m):ℂ)*((↑(Real.pi-2*adjacentHalfAngle n):ℂ)*Complex.I) =
      (m:ℂ)*(2*Real.pi*Complex.I) + ((↑(-4*(m:ℝ)*adjacentHalfAngle n):ℂ)*Complex.I) := by
    push_cast
    ring
  rw [h,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,one_mul]

theorem adjacent_continuous_flow (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => adjacentResponse n ^ (2*clock t n)) atTop
      (𝓝 (Complex.exp ((↑(-t):ℂ)*Complex.I))) := by
  simp only [adjacentResponse_even_power]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (angle_clock_limit t ht)).mul_const Complex.I)

noncomputable def limitFlow (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((↑(-t):ℂ)*Complex.I)*z

theorem limitFlow_zero (z : ℂ) : limitFlow 0 z = z := by simp [limitFlow]

theorem limitFlow_comp (t u : ℝ) (z : ℂ) :
    limitFlow (t+u) z = limitFlow t (limitFlow u z) := by
  unfold limitFlow
  rw [show (↑(-(t+u)):ℂ)*Complex.I = (↑(-t):ℂ)*Complex.I + (↑(-u):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_add,mul_assoc]

theorem limitFlow_continuous (z : ℂ) : Continuous (fun t => limitFlow t z) := by
  unfold limitFlow
  fun_prop

theorem limitFlow_orientation :
    limitFlow (Real.pi/2) 1 ≠ Complex.exp ((↑(Real.pi/2):ℂ)*Complex.I) := by
  intro h
  unfold limitFlow at h
  rw [mul_one,Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.sin_neg,Real.sin_pi_div_two] at h
  have hi := congrArg Complex.im h
  norm_num [Complex.add_im,Complex.mul_im] at hi

end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.adjacent_continuous_flow
#print axioms CNNA.FoilClassical.limitFlow_zero
#print axioms CNNA.FoilClassical.limitFlow_comp
#print axioms CNNA.FoilClassical.limitFlow_continuous
#print axioms CNNA.FoilClassical.limitFlow_orientation
