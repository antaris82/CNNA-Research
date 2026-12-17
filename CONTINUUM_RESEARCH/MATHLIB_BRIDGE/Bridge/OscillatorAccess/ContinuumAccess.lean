import FoilCandidate.FoilSemiclassicalOscillator
-- CL-98 (claim 7a88fcc148124ba28ac2ec96707c6ec3): accepted candidate file candidates/CL-98/7a88fcc148124ba28ac2ec96707c6ec3/ContinuumAccess.lean, body verbatim; integrated as comparison module Bridge.OscillatorAccess.ContinuumAccess.
-- No import line was renamed; all other lines are unchanged.

open Filter Topology LocalStar.Rootless CNNAComparison

namespace CNNA.FoilClassical

noncomputable section

theorem ew_loc_oscillator_factor_iff (t : ℝ) :
    (∃ f : ℝ → ℝ, ∀ z : ℂ, oscillatorX z t = f z.re) ↔ Real.sin t = 0 := by
    constructor
    · intro h
      obtain ⟨f,hf⟩ := h
      have h0 := hf (0 : ℂ)
      have hi := hf Complex.I
      rw [(oscillator_coordinates 0 t).1] at h0
      rw [(oscillator_coordinates Complex.I t).1] at hi
      simp only [Complex.zero_re,Complex.zero_im,mul_zero,add_zero] at h0
      simp only [Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add] at hi
      exact hi.trans h0.symm
    · intro h
      refine ⟨fun x => Real.cos t*x,fun z => ?_⟩
      rw [(oscillator_coordinates z t).1,h,zero_mul,add_zero]

theorem ew_loc_oscillator_pair_injective (t : ℝ) (ht : Real.sin t ≠ 0) :
    Function.Injective (fun z : ℂ => (z.re,oscillatorX z t)) := by
    intro z w h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    dsimp only at hx hy
    rw [(oscillator_coordinates z t).1,(oscillator_coordinates w t).1,hx] at hy
    exact Complex.ext hx (mul_left_cancel₀ ht (add_left_cancel hy))

theorem ew_loc_oscillator_equal_energy_witness (t : ℝ) (ht : Real.sin t ≠ 0) :
    let z := Complex.I
    let w := -Complex.I
    z.re = w.re ∧ z.re^2+z.im^2 = w.re^2+w.im^2 ∧ oscillatorX z t ≠ oscillatorX w t := by
    dsimp only
    rw [(oscillator_coordinates Complex.I t).1,(oscillator_coordinates (-Complex.I) t).1]
    simp only [Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,mul_zero,
      zero_add,mul_one,mul_neg,neg_sq]
    refine ⟨True.intro,True.intro,?_⟩
    intro he
    apply ht
    linarith

theorem ew_loc_raw_increment_zero (p : OmegaNode TreeN.zero)
    (c : ∀ n : ℕ, Child (r248Arity (path n))) (z : ℂ) :
    Tendsto (fun n => baseRead p n 2 (c n) z - baseRead p n 0 (c n) z) atTop (𝓝 0) := by
    have h := (base_read_derivative_limit p c z).mul chord_tends_zero
    rw [mul_zero] at h
    refine h.congr (fun n => ?_)
    field_simp [(chord_pos n).ne']

theorem ew_loc_oscillator_factor_with_energy_iff (t : ℝ) :
    (∃ f : ℝ × ℝ → ℝ,
      ∀ z : ℂ, oscillatorX z t = f (z.re,z.re^2+z.im^2)) ↔ Real.sin t = 0 := by
    constructor
    · rintro ⟨f,hf⟩
      by_contra ht
      obtain ⟨hx,he,hne⟩ := ew_loc_oscillator_equal_energy_witness t ht
      exact hne ((hf _).trans ((congrArg f (Prod.ext hx he)).trans (hf _).symm))
    · intro ht
      obtain ⟨f,hf⟩ := (ew_loc_oscillator_factor_iff t).mpr ht
      exact ⟨fun x => f x.1,hf⟩

theorem ew_loc_oscillator_pair_injective_iff (t : ℝ) :
    Function.Injective (fun z : ℂ => (z.re,oscillatorX z t)) ↔ Real.sin t ≠ 0 := by
    constructor
    · intro h hs
      have hI : (0 : ℂ) = Complex.I := by
        apply h
        obtain ⟨f,hf⟩ := (ew_loc_oscillator_factor_iff t).mpr hs
        exact Prod.ext (by simp only [Complex.zero_re,Complex.I_re])
          ((hf 0).trans (by rw [Complex.zero_re,← Complex.I_re,← hf Complex.I]))
      have hi := congrArg Complex.im hI
      rw [Complex.zero_im,Complex.I_im] at hi
      exact zero_ne_one hi
    · exact ew_loc_oscillator_pair_injective t

theorem ew_loc_oscillator_reconstruct (z : ℂ) (t : ℝ) (ht : Real.sin t ≠ 0) :
    (oscillatorX z t - Real.cos t*z.re)/Real.sin t = z.im := by
    rw [(oscillator_coordinates z t).1]
    field_simp [ht]
    ring

theorem ew_loc_oscillator_reconstruction_noise (z : ℂ) (t u v e₀ e₁ : ℝ)
    (ht : Real.sin t ≠ 0) (h₀ : |u-z.re| ≤ e₀) (h₁ : |v-oscillatorX z t| ≤ e₁) :
    |(v-Real.cos t*u)/Real.sin t-z.im| ≤ (e₁+|Real.cos t| * e₀)/|Real.sin t| := by
    have he : (v-Real.cos t*u)/Real.sin t-z.im =
        ((v-oscillatorX z t)-Real.cos t*(u-z.re))/Real.sin t := by
      rw [(oscillator_coordinates z t).1]
      field_simp [ht]
      ring
    rw [he,abs_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul]
    exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))

theorem ew_loc_oscillator_second_error_exact (z : ℂ) (t v : ℝ) (ht : Real.sin t ≠ 0) :
    |(v-Real.cos t*z.re)/Real.sin t-z.im| = |v-oscillatorX z t|/|Real.sin t| := by
    have he : (v-Real.cos t*z.re)/Real.sin t-z.im =
        (v-oscillatorX z t)/Real.sin t := by
      rw [(oscillator_coordinates z t).1]
      field_simp [ht]
      ring
    rw [he,abs_div]

theorem ew_loc_oscillator_actual_pair_limit (p : OmegaNode TreeN.zero)
    (c : ∀ n : ℕ, Child (r248Arity (path n))) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => (baseRead p n 0 (c n) z,baseRead p n (2*chordClock t n) (c n) z))
      atTop (𝓝 (z.re,oscillatorX z t)) := by
    simp only [base_read_zero_step]
    exact tendsto_const_nhds.prodMk_nhds (oscillator_actual_position_limit p c z t ht)

theorem ew_loc_oscillator_derivative_recovers (z : ℂ) :
    deriv (oscillatorX z) 0 = z.im := by
    rw [(oscillator_position_derivative z 0).deriv,(oscillator_initial z).2]

theorem ew_loc_oscillator_fixed_tick_two_limits (p : OmegaNode TreeN.zero)
    (c : ∀ n : ℕ, Child (r248Arity (path n))) (z : ℂ) (hz : z.im ≠ 0) :
    Tendsto (fun n => baseRead p n 2 (c n) z - baseRead p n 0 (c n) z) atTop (𝓝 0) ∧
    Tendsto (fun n => (baseRead p n 2 (c n) z - baseRead p n 0 (c n) z)/chord n)
      atTop (𝓝 (deriv (oscillatorX z) 0)) ∧ deriv (oscillatorX z) 0 ≠ 0 := by
    exact ⟨ew_loc_raw_increment_zero p c z,oscillator_middle_rate_is_top_derivative p c z,
      fun h => hz ((ew_loc_oscillator_derivative_recovers z).symm.trans h)⟩

theorem ew_loc_oscillator_scaled_noise_limit (p : OmegaNode TreeN.zero)
    (c : ∀ n : ℕ, Child (r248Arity (path n))) (z : ℂ)
    (u v e₀ e₁ : ℕ → ℝ)
    (hu : ∀ n, |u n-baseRead p n 0 (c n) z| ≤ e₀ n)
    (hv : ∀ n, |v n-baseRead p n 2 (c n) z| ≤ e₁ n)
    (he : Tendsto (fun n => (e₀ n+e₁ n)/chord n) atTop (𝓝 0)) :
    Tendsto (fun n => (v n-u n)/chord n) atTop (𝓝 (deriv (oscillatorX z) 0)) := by
    let Δ := fun n => ((v n-baseRead p n 2 (c n) z)-(u n-baseRead p n 0 (c n) z))/chord n
    have hΔ : Tendsto Δ atTop (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) he
      simp only [Real.dist_eq,sub_zero,Δ,abs_div,abs_of_pos (chord_pos n)]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hu n,hv n])) (chord_pos n).le
    have hh := (oscillator_middle_rate_is_top_derivative p c z).add hΔ
    rw [add_zero] at hh
    refine hh.congr (fun n => ?_)
    dsimp only [Δ]
    rw [← add_div]
    congr 1
    ring

end

end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.ew_loc_oscillator_factor_iff
#print axioms CNNA.FoilClassical.ew_loc_oscillator_pair_injective
#print axioms CNNA.FoilClassical.ew_loc_oscillator_equal_energy_witness
#print axioms CNNA.FoilClassical.ew_loc_raw_increment_zero
#print axioms CNNA.FoilClassical.ew_loc_oscillator_factor_with_energy_iff
#print axioms CNNA.FoilClassical.ew_loc_oscillator_pair_injective_iff
#print axioms CNNA.FoilClassical.ew_loc_oscillator_reconstruct
#print axioms CNNA.FoilClassical.ew_loc_oscillator_reconstruction_noise
#print axioms CNNA.FoilClassical.ew_loc_oscillator_actual_pair_limit
#print axioms CNNA.FoilClassical.ew_loc_oscillator_derivative_recovers
#print axioms CNNA.FoilClassical.ew_loc_oscillator_fixed_tick_two_limits
#print axioms CNNA.FoilClassical.ew_loc_oscillator_second_error_exact
#print axioms CNNA.FoilClassical.ew_loc_oscillator_scaled_noise_limit
