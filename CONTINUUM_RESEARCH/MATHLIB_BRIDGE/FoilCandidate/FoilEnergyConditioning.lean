import FoilCandidate.FoilEnergyReadout

open LocalStar.Rootless CNNAComparison Filter Topology
namespace CNNA.FoilClassical

noncomputable section

local notation "O" => OmegaNode TreeN.zero

def phaseDet (u v : ℂ) : ℝ :=
    u.im^2*(-v.re*v.im) - v.im^2*(-u.re*u.im)

def phaseCoeff₀ (u v : ℂ) : ℝ := (v.im^2*u.re^2 - u.im^2*v.re^2) / phaseDet u v
def phaseCoeff₁ (u v : ℂ) : ℝ := -v.im^2 / phaseDet u v
def phaseCoeff₂ (u v : ℂ) : ℝ := u.im^2 / phaseDet u v

def phaseGain (u v : ℂ) : ℝ :=
    |phaseCoeff₀ u v| + |phaseCoeff₁ u v| + |phaseCoeff₂ u v|

def energyPhaseEstimate (u v : ℂ) (e₀ e₁ e₂ : ℝ) : ℝ :=
    phaseCoeff₀ u v*e₀ + phaseCoeff₁ u v*e₁ + phaseCoeff₂ u v*e₂

theorem phase_estimate_exact (u v z : ℂ) (h : phaseDet u v ≠ 0) :
    energyPhaseEstimate u v (z.re^2) ((u*z).re^2) ((v*z).re^2) = phaseProduct z := by
    unfold energyPhaseEstimate phaseCoeff₀ phaseCoeff₁ phaseCoeff₂ phaseProduct
    rw [Complex.mul_re, Complex.mul_re]
    field_simp [h]
    unfold phaseDet
    ring

theorem phase_estimate_noisy (u v z : ℂ) (e₀ e₁ e₂ ε : ℝ) (h : phaseDet u v ≠ 0)
    (h₀ : |e₀-z.re^2| ≤ ε) (h₁ : |e₁-(u*z).re^2| ≤ ε) (h₂ : |e₂-(v*z).re^2| ≤ ε) :
    |energyPhaseEstimate u v e₀ e₁ e₂-phaseProduct z| ≤ phaseGain u v * ε := by
    rw [← phase_estimate_exact u v z h]
    unfold energyPhaseEstimate phaseGain
    rw [show phaseCoeff₀ u v*e₀+phaseCoeff₁ u v*e₁+phaseCoeff₂ u v*e₂ -
            (phaseCoeff₀ u v*z.re^2+phaseCoeff₁ u v*(u*z).re^2+phaseCoeff₂ u v*(v*z).re^2) =
            phaseCoeff₀ u v*(e₀-z.re^2)+phaseCoeff₁ u v*(e₁-(u*z).re^2)+
                phaseCoeff₂ u v*(e₂-(v*z).re^2) by ring]
    have ha := abs_add_le (phaseCoeff₀ u v*(e₀-z.re^2)+phaseCoeff₁ u v*(e₁-(u*z).re^2))
        (phaseCoeff₂ u v*(e₂-(v*z).re^2))
    have hb := abs_add_le (phaseCoeff₀ u v*(e₀-z.re^2)) (phaseCoeff₁ u v*(e₁-(u*z).re^2))
    simp only [abs_mul] at ha hb
    have hc₀ := mul_le_mul_of_nonneg_left h₀ (abs_nonneg (phaseCoeff₀ u v))
    have hc₁ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (phaseCoeff₁ u v))
    have hc₂ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (phaseCoeff₂ u v))
    rw [add_mul, add_mul]
    linarith only [ha,hb,hc₀,hc₁,hc₂]

def firstDelay (n : ℕ) : ℂ := adjacentResponse n ^ (2*clock (Real.pi/4) n)
def secondDelay (n : ℕ) : ℂ := adjacentResponse n ^ (2*clock (Real.pi-Real.pi/4) n)

def firstLimit : ℂ := ⟨Real.sqrt 2/2, -(Real.sqrt 2/2)⟩
def secondLimit : ℂ := ⟨-(Real.sqrt 2/2), -(Real.sqrt 2/2)⟩

private theorem phase_limit_value (t : ℝ) :
    Complex.exp ((↑(-t):ℂ)*Complex.I) = ⟨Real.cos t, -Real.sin t⟩ := by
    apply Complex.ext <;>
        simp only [Complex.exp_mul_I, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add,
            mul_one, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
            Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.cos_neg, Real.sin_neg]

theorem delays_limit :
    Tendsto (fun n => (firstDelay n, secondDelay n)) atTop (𝓝 (firstLimit, secondLimit)) := by
    have h₁ : Tendsto firstDelay atTop (𝓝 firstLimit) := by
        have h := adjacent_continuous_flow (Real.pi/4) (by positivity)
        rw [phase_limit_value, Real.cos_pi_div_four, Real.sin_pi_div_four] at h
        exact h
    have h₂ : Tendsto secondDelay atTop (𝓝 secondLimit) := by
        have h := adjacent_continuous_flow (Real.pi-Real.pi/4) (by linarith [Real.pi_pos])
        rw [phase_limit_value, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
            Real.sin_pi_div_four] at h
        exact h
    exact h₁.prodMk_nhds h₂

theorem phase_det_limit_value : phaseDet firstLimit secondLimit = -(1/2) := by
    unfold phaseDet firstLimit secondLimit
    change (-(Real.sqrt 2/2))^2*(-(-(Real.sqrt 2/2))*(-(Real.sqrt 2/2))) -
        (-(Real.sqrt 2/2))^2*(-(Real.sqrt 2/2)*(-(Real.sqrt 2/2))) = _
    have hs : (Real.sqrt 2/2)^2 = (1:ℝ)/2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc
        _ = -2 * ((Real.sqrt 2/2)^2)^2 := by ring
        _ = _ := by rw [hs]; norm_num

theorem phase_gain_limit_value : phaseGain firstLimit secondLimit = 2 := by
    have hs : (Real.sqrt 2/2)^2 = (1:ℝ)/2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    unfold phaseGain phaseCoeff₀ phaseCoeff₁ phaseCoeff₂
    rw [phase_det_limit_value]
    change |((-(Real.sqrt 2/2))^2 * (Real.sqrt 2/2)^2 -
        (-(Real.sqrt 2/2))^2 * (-(Real.sqrt 2/2))^2) / (-(1/2))| +
        |(-((-(Real.sqrt 2/2))^2)) / (-(1/2))| +
        |(-(Real.sqrt 2/2))^2 / (-(1/2))| = 2
    rw [neg_sq, hs]
    norm_num

theorem delayed_phase_gain_limit :
    Tendsto (fun n => phaseGain (firstDelay n) (secondDelay n)) atTop (𝓝 2) := by
    have hd : phaseDet firstLimit secondLimit ≠ 0 := by
        rw [phase_det_limit_value]; norm_num
    let D : ℂ × ℂ → ℝ := fun p => phaseDet p.1 p.2
    have dcon : Continuous D := by unfold D phaseDet; fun_prop
    have a₀ : Continuous (fun p : ℂ × ℂ => p.2.im^2*p.1.re^2-p.1.im^2*p.2.re^2) := by fun_prop
    have a₁ : Continuous (fun p : ℂ × ℂ => -p.2.im^2) := by fun_prop
    have a₂ : Continuous (fun p : ℂ × ℂ => p.1.im^2) := by fun_prop
    have h : ContinuousAt (fun p : ℂ × ℂ => phaseGain p.1 p.2) (firstLimit, secondLimit) :=
        (((a₀.continuousAt.div dcon.continuousAt hd).abs).add
            (a₁.continuousAt.div dcon.continuousAt hd).abs).add
            (a₂.continuousAt.div dcon.continuousAt hd).abs
    have h' := h.tendsto.comp delays_limit
    change Tendsto _ _ (𝓝 (phaseGain firstLimit secondLimit)) at h'
    rw [phase_gain_limit_value] at h'
    exact h'

theorem finite_delays_phase_bound (p : O) (c : ∀ n : ℕ, Child (r248Arity (path n)))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : ℂ) (w₀ w₁ w₂ ε : ℝ), 0 ≤ ε →
        |w₀ - tap p n 0 (c n) z| ≤ ε →
        |w₁ - tap p n (2*clock (Real.pi/4) n) (c n) z| ≤ ε →
        |w₂ - tap p n (2*clock (Real.pi-Real.pi/4) n) (c n) z| ≤ ε →
        |energyPhaseEstimate (firstDelay n) (secondDelay n) w₀ w₁ w₂-phaseProduct z| ≤
            (2+η)*ε := by
    have hd : Continuous (fun p : ℂ × ℂ => phaseDet p.1 p.2) := by unfold phaseDet; fun_prop
    have hd' := (hd.tendsto (firstLimit, secondLimit)).comp delays_limit
    change Tendsto (fun n => phaseDet (firstDelay n) (secondDelay n)) _ _ at hd'
    change Tendsto _ _ (𝓝 (phaseDet firstLimit secondLimit)) at hd'
    rw [phase_det_limit_value] at hd'
    have hneg := hd'.eventually (gt_mem_nhds (show (-(1/2):ℝ) < 0 by norm_num))
    have hgain := delayed_phase_gain_limit.eventually (gt_mem_nhds (show (2:ℝ) < 2+η by linarith))
    filter_upwards [hneg, hgain] with n hn hg z w₀ w₁ w₂ ε he h₀ h₁ h₂
    simp only [tap, observed_exact, pow_zero, one_mul] at h₀ h₁ h₂
    exact (phase_estimate_noisy (firstDelay n) (secondDelay n) z w₀ w₁ w₂ ε
        (ne_of_lt hn) h₀ h₁ h₂).trans (mul_le_mul_of_nonneg_right hg.le he)

theorem full_trace_any_decoder_lower_bound (p : O) (n : ℕ)
    (c : Child (r248Arity (path n))) (ε : ℝ) (he : 0 ≤ ε)
    (decode : (ℕ → ℝ) → ℝ) :
    ∃ (z : ℂ) (w : ℕ → ℝ), total z = 1+ε^2 ∧
        (∀ i, |w i-tap p n i c z| ≤ ε) ∧
        2*ε ≤ |decode w-phaseProduct z| := by
    let x : ℂ := ⟨1, ε⟩
    let y : ℂ := ⟨1, -ε⟩
    let w (i : ℕ) := (tap p n i c x + tap p n i c y)/2
    have hex (i : ℕ) : |w i-tap p n i c x| ≤ ε ∧ |w i-tap p n i c y| ≤ ε := by
        let a := (adjacentResponse n ^ i).re
        let b := (adjacentResponse n ^ i).im
        have hn : a^2+b^2=1 := delayed_rotation_norm n i
        have hab : |2*a*b| ≤ 1 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
            have h := sq_nonneg (|a|-|b|)
            nlinarith only [h, sq_abs a, sq_abs b, hn]
        have h₁ : tap p n i c x = (a-b*ε)^2 := by
            rw [tap, observed_exact, Complex.mul_re]
            change (a*1-b*ε)^2 = _
            rw [mul_one]
        have h₂ : tap p n i c y = (a+b*ε)^2 := by
            rw [tap, observed_exact, Complex.mul_re]
            change (a*1-b*(-ε))^2 = _
            ring
        dsimp only [w]
        rw [h₁,h₂]
        rw [show ((a-b*ε)^2+(a+b*ε)^2)/2-(a-b*ε)^2 = (2*a*b)*ε by ring,
            show ((a-b*ε)^2+(a+b*ε)^2)/2-(a+b*ε)^2 = (-(2*a*b))*ε by ring]
        rw [abs_mul (2*a*b) ε, abs_mul (-(2*a*b)) ε, abs_neg, abs_of_nonneg he]
        have h := mul_le_mul_of_nonneg_right hab he
        rw [one_mul] at h
        exact ⟨h,h⟩
    have hx : phaseProduct x = 2*ε := by
        change 2*1*ε = _
        ring
    have hy : phaseProduct y = -(2*ε) := by
        change 2*1*(-ε) = _
        ring
    by_cases h : 0 ≤ decode w
    · refine ⟨y, w, ?_, fun i => (hex i).2, ?_⟩
      · change 1^2+(-ε)^2 = _
        ring
      · rw [hy, abs_of_nonneg (by linarith only [h,he])]
        linarith only [h]
    · refine ⟨x, w, ?_, fun i => (hex i).1, ?_⟩
      · change 1^2+ε^2 = _
        ring
      · rw [hx, abs_of_nonpos (by linarith only [le_of_not_ge h,he])]
        linarith only [le_of_not_ge h]


theorem three_tap_any_decoder_lower_bound (p : O) (n m k : ℕ)
    (c : Child (r248Arity (path n))) (ε : ℝ) (he : 0 ≤ ε)
    (decode : ℝ → ℝ → ℝ → ℝ) :
    ∃ (z : ℂ) (w₀ w₁ w₂ : ℝ), total z = 1+ε^2 ∧
        |w₀-tap p n 0 c z| ≤ ε ∧ |w₁-tap p n m c z| ≤ ε ∧
        |w₂-tap p n k c z| ≤ ε ∧
        2*ε ≤ |decode w₀ w₁ w₂-phaseProduct z| := by
    obtain ⟨z,w,hE,hdata,hlower⟩ :=
        full_trace_any_decoder_lower_bound p n c ε he (fun w => decode (w 0) (w m) (w k))
    exact ⟨z,w 0,w m,w k,hE,hdata 0,hdata m,hdata k,hlower⟩

end
end CNNA.FoilClassical
#print axioms CNNA.FoilClassical.phase_estimate_exact
#print axioms CNNA.FoilClassical.phase_estimate_noisy
#print axioms CNNA.FoilClassical.delays_limit
#print axioms CNNA.FoilClassical.phase_det_limit_value
#print axioms CNNA.FoilClassical.phase_gain_limit_value
#print axioms CNNA.FoilClassical.delayed_phase_gain_limit
#print axioms CNNA.FoilClassical.finite_delays_phase_bound
#print axioms CNNA.FoilClassical.three_tap_any_decoder_lower_bound
#print axioms CNNA.FoilClassical.full_trace_any_decoder_lower_bound
