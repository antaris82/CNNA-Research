import FoilCandidate.FoilRegionalLimit
import Phase3_0198.GenesisFoilAutonomy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Filter Topology LocalStar.Rootless CNNAComparison
namespace CNNA.FoilClassical

noncomputable section

local notation "O" => OmegaNode TreeN.zero

def responseActionScale (n : ℕ) : ℝ := chord n / 4

theorem response_action_scale_positive (n : ℕ) : 0 < responseActionScale n :=
  div_pos (chord_pos n) (by norm_num)

theorem response_action_scale_sq (n : ℕ) :
    responseActionScale n ^ 2 = (1-adjacentLambda n)*adjacentLambda n := by
  have hle : adjacentLambda n ≤ 1 := by
    unfold adjacentLambda
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (n:ℝ))]
  calc
    _ = (Real.sqrt (1-adjacentLambda n) * adjacentRoot n)^2 := by
      unfold responseActionScale chord
      ring
    _ = _ := by rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hle),adjacentRoot_sq]

theorem response_action_scale_vanishes : Tendsto responseActionScale atTop (𝓝 0) := by
  have h := chord_tends_zero.div_const (4:ℝ)
  exact (by simpa only [zero_div] using h : Tendsto (fun n => chord n / 4) atTop (𝓝 0))

theorem response_action_scale_arity :
    Tendsto (fun n : ℕ => ((n:ℝ)+2)*responseActionScale n) atTop (𝓝 1) := by
  have h := chord_scaled.div_const (4:ℝ)
  rw [show (4:ℝ)/4 = 1 by norm_num] at h
  refine h.congr (fun n => ?_)
  unfold responseActionScale
  ring

theorem native_defect_action_scale (n : ℕ) :
    rationalValue (ffAngleEnergyQ (ffGapAdjacent (path n))) = responseActionScale n ^ 2 := by
  rw [ffAngleEnergyQ,rational_mul,rational_add,rational_one,rational_neg,
    adjacent_lambda_value,response_action_scale_sq]
  ring

theorem actual_commutator_action_scale (p : O) (n : ℕ) (c : Child (r248Arity (path n))) :
    let x := r249Eta p (path n) [c]
    let a := r249Base p (path n)
    let d := r249Deep p (path n) (TreeN.succ (path n)) [c]
    let k := omegaHaarCompletion_commutator p a d x
    realValue (omegaHaarCompletion_pair p k k) = responseActionScale n ^ 2 := by
  dsimp only
  rw [ff_foil_residual_commutator_pair p _ _ _ _ (p3cy_adjacent_angle_mode p (path n) c)]
  have he := p3cy_adjacent_angle_unit p (path n) c
  rw [← omegaHaarCompletion_pair_self] at he
  rw [he,CSR.mul_one,real_ofQ]; exact native_defect_action_scale n

def oscillatorX (z : ℂ) (t : ℝ) : ℝ := (limitFlow t z).re

def oscillatorY (z : ℂ) (t : ℝ) : ℝ := (limitFlow t z).im

theorem oscillator_coordinates (z : ℂ) (t : ℝ) :
    oscillatorX z t = Real.cos t*z.re + Real.sin t*z.im ∧
    oscillatorY z t = Real.cos t*z.im - Real.sin t*z.re := by
  unfold oscillatorX oscillatorY limitFlow
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,zero_add,mul_one,
    Complex.ofReal_re,Complex.ofReal_im,Real.cos_neg,Real.sin_neg]
  constructor <;> ring

theorem oscillator_position_derivative (z : ℂ) (t : ℝ) :
    HasDerivAt (oscillatorX z) (oscillatorY z t) t := by
  have hx : oscillatorX z = fun s => Real.cos s*z.re + Real.sin s*z.im :=
    funext (fun s => (oscillator_coordinates z s).1)
  rw [hx,(oscillator_coordinates z t).2]
  have h := ((Real.hasDerivAt_cos t).mul_const z.re).add ((Real.hasDerivAt_sin t).mul_const z.im)
  rw [show (-Real.sin t)*z.re + Real.cos t*z.im = Real.cos t*z.im - Real.sin t*z.re by ring] at h
  exact h

theorem oscillator_momentum_derivative (z : ℂ) (t : ℝ) :
    HasDerivAt (oscillatorY z) (-oscillatorX z t) t := by
  have hy : oscillatorY z = fun s => Real.cos s*z.im - Real.sin s*z.re :=
    funext (fun s => (oscillator_coordinates z s).2)
  rw [hy,(oscillator_coordinates z t).1]
  have h := ((Real.hasDerivAt_cos t).mul_const z.im).sub ((Real.hasDerivAt_sin t).mul_const z.re)
  rw [show (-Real.sin t)*z.im - Real.cos t*z.re = -(Real.cos t*z.re + Real.sin t*z.im) by ring] at h
  exact h

theorem oscillator_second_derivative (z : ℂ) (t : ℝ) :
    deriv (deriv (oscillatorX z)) t = -oscillatorX z t := by
  have hd : deriv (oscillatorX z) = oscillatorY z :=
    funext (fun s => (oscillator_position_derivative z s).deriv)
  rw [hd]
  exact (oscillator_momentum_derivative z t).deriv

theorem oscillator_initial (z : ℂ) : oscillatorX z 0 = z.re ∧ oscillatorY z 0 = z.im := by
  exact ⟨congrArg Complex.re (limitFlow_zero z),congrArg Complex.im (limitFlow_zero z)⟩

theorem oscillator_energy_conserved (z : ℂ) (t : ℝ) :
    (oscillatorX z t ^ 2 + oscillatorY z t ^ 2)/2 = (z.re ^ 2 + z.im ^ 2)/2 := by
  rw [(oscillator_coordinates z t).1,(oscillator_coordinates z t).2]
  linear_combination ((z.re^2+z.im^2)/2) * (Real.sin_sq_add_cos_sq t)

theorem oscillator_actual_position_limit (p : O) (c : ∀ n : ℕ, Child (r248Arity (path n)))
    (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => baseRead p n (2*chordClock t n) (c n) z) atTop (𝓝 (oscillatorX z t)) := by
  simp only [base_read_exact,oscillatorX,limitFlow]
  exact (Complex.continuous_re.tendsto _).comp ((chord_clock_flow t ht).mul_const z)

theorem oscillator_middle_rate_is_top_derivative (p : O)
    (c : ∀ n : ℕ, Child (r248Arity (path n))) (z : ℂ) :
    Tendsto (fun n => (baseRead p n 2 (c n) z - baseRead p n 0 (c n) z)/chord n)
      atTop (𝓝 (deriv (oscillatorX z) 0)) := by
  rw [(oscillator_position_derivative z 0).deriv,(oscillator_initial z).2]
  exact base_read_derivative_limit p c z
end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.response_action_scale_positive
#print axioms CNNA.FoilClassical.response_action_scale_sq
#print axioms CNNA.FoilClassical.response_action_scale_vanishes
#print axioms CNNA.FoilClassical.response_action_scale_arity
#print axioms CNNA.FoilClassical.native_defect_action_scale
#print axioms CNNA.FoilClassical.actual_commutator_action_scale
#print axioms CNNA.FoilClassical.oscillator_coordinates
#print axioms CNNA.FoilClassical.oscillator_position_derivative
#print axioms CNNA.FoilClassical.oscillator_momentum_derivative
#print axioms CNNA.FoilClassical.oscillator_second_derivative
#print axioms CNNA.FoilClassical.oscillator_initial
#print axioms CNNA.FoilClassical.oscillator_energy_conserved
#print axioms CNNA.FoilClassical.oscillator_actual_position_limit
#print axioms CNNA.FoilClassical.oscillator_middle_rate_is_top_derivative
