import FoilCandidate.FoilFlowBridge
import Phase3_0200.FoilEnergyNative

open LocalStar.Rootless CNNAComparison Filter Topology
namespace CNNA.FoilClassical

noncomputable section

local notation "O" => OmegaNode TreeN.zero

def tap (p : O) (n m : ℕ) (c : Child (r248Arity (path n))) (z : ℂ) : ℝ :=
    (observed p n m c z).re ^ 2

def total (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2
def contrast (z : ℂ) : ℝ := z.re ^ 2 - z.im ^ 2
def phaseProduct (z : ℂ) : ℝ := 2*z.re*z.im

theorem projective_circle (z : ℂ) : contrast z ^ 2 + phaseProduct z ^ 2 = total z ^ 2 := by
    unfold contrast phaseProduct total
    ring

theorem initial_tap (p : O) (n : ℕ) (c : Child (r248Arity (path n))) (z : ℂ) :
    2*tap p n 0 c z - total z = contrast z := by
    rw [tap, observed_exact, pow_zero, one_mul]
    unfold total contrast
    ring

theorem delayed_tap (p : O) (n m : ℕ) (c : Child (r248Arity (path n))) (z : ℂ)
    (h : ((adjacentResponse n ^ m).re)^2 + ((adjacentResponse n ^ m).im)^2 = 1) :
    let a := (adjacentResponse n ^ m).re
    let b := -(adjacentResponse n ^ m).im
    2*tap p n m c z - total z = (a^2-b^2)*contrast z + (2*a*b)*phaseProduct z := by
    dsimp only
    rw [tap, observed_exact, Complex.mul_re]
    unfold total contrast phaseProduct
    linear_combination (z.re^2 + z.im^2)*h

theorem equal_taps_equal_projective (p : O) (n m : ℕ)
    (c : Child (r248Arity (path n))) (z w : ℂ)
    (u : ((adjacentResponse n ^ m).re)^2 + ((adjacentResponse n ^ m).im)^2 = 1)
    (g : 2*(adjacentResponse n ^ m).re * (-(adjacentResponse n ^ m).im) ≠ 0)
    (hE : total z = total w)
    (h0 : tap p n 0 c z = tap p n 0 c w) (hm : tap p n m c z = tap p n m c w) :
    contrast z = contrast w ∧ phaseProduct z = phaseProduct w := by
    have hq : contrast z = contrast w := by
        rw [← initial_tap p n c z, ← initial_tap p n c w, h0, hE]
    have hz := delayed_tap p n m c z u
    have hw := delayed_tap p n m c w u
    dsimp only at hz hw
    rw [hm, hE, hq, hw] at hz
    exact ⟨hq, mul_left_cancel₀ g (add_left_cancel hz.symm)⟩

theorem tap_limit (p : O) (c : ∀ n : ℕ, Child (r248Arity (path n)))
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    Tendsto (fun n => tap p n (2*clock t n) (c n) z) atTop
        (𝓝 ((Real.cos t*z.re + Real.sin t*z.im)^2)) := by
    have h := (Complex.continuous_re.tendsto _).comp (native_continuous_flow p c t ht z)
    have hval : (Complex.exp ((↑(-t):ℂ)*Complex.I)*z).re =
            Real.cos t*z.re + Real.sin t*z.im := by
        rw [Complex.mul_re, Complex.exp_mul_I, Complex.add_re, Complex.add_im]
        simp only [Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add,
            mul_one, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
            Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.cos_neg, Real.sin_neg]
        ring
    change Tendsto (fun n => (observed p n (2*clock t n) (c n) z).re ^ 2) atTop _
    rw [← hval]
    exact h.pow 2

theorem quarter_tap_limit (p : O) (c : ∀ n : ℕ, Child (r248Arity (path n))) (z : ℂ) :
    Tendsto (fun n => tap p n (2*clock (Real.pi/4) n) (c n) z) atTop
        (𝓝 ((total z + phaseProduct z)/2)) := by
    have hv : (Real.cos (Real.pi/4)*z.re + Real.sin (Real.pi/4)*z.im)^2 =
            (total z + phaseProduct z)/2 := by
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
        unfold total phaseProduct
        have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
        calc
            _ = (Real.sqrt 2)^2 * (z.re+z.im)^2 / 4 := by ring
            _ = _ := by rw [h]; ring
    rw [← hv]
    exact tap_limit p c (Real.pi/4) (by positivity) z

theorem quarter_read_noise (e E r δ ε : ℝ)
    (h : e = (E+r)/2) (herr : |δ| ≤ ε) : |(2*(e+δ)-E)-r| ≤ 2*ε := by
    have h' : (2*(e+δ)-E)-r = 2*δ := by linarith
    rw [h', abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left herr (by norm_num)

theorem tap_is_native (p : O) (n m : ℕ) (c : Child (r248Arity (path n))) (z : ℂ) :
    tap p n m c z =
        realValue (ffFoilEnergyTap p (path n) c (path m) (realInput z.re) (realInput z.im)) := by
    unfold tap observed evaluatedCoord ffFoilEnergyTap
    dsimp only
    rw [real_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, Complex.ofReal_im, pow_two]
    ring

theorem projective_coordinates_fibre (z w : ℂ)
    (hq : contrast z = contrast w) (hr : phaseProduct z = phaseProduct w) :
    z = w ∨ z = -w := by
    have h : z^2 = w^2 := by
        apply Complex.ext
        · rw [pow_two, pow_two, Complex.mul_re, Complex.mul_re]
          unfold contrast at hq
          simpa only [pow_two] using hq
        · rw [pow_two, pow_two, Complex.mul_im, Complex.mul_im]
          unfold phaseProduct at hr
          linear_combination hr
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem delayed_rotation_norm (n m : ℕ) :
    ((adjacentResponse n ^ m).re)^2 + ((adjacentResponse n ^ m).im)^2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_pow,
        adjacentResponse_phase, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, one_pow]

theorem two_taps_projective_fibre (p : O) (n m : ℕ)
    (c : Child (r248Arity (path n))) (z w : ℂ)
    (g : 2*(adjacentResponse n ^ m).re * (-(adjacentResponse n ^ m).im) ≠ 0)
    (hE : total z = total w)
    (h0 : tap p n 0 c z = tap p n 0 c w) (hm : tap p n m c z = tap p n m c w) :
    z = w ∨ z = -w := by
    have h := equal_taps_equal_projective p n m c z w (delayed_rotation_norm n m) g hE h0 hm
    exact projective_coordinates_fibre z w h.1 h.2

theorem complementary_quarter_tap_limit (p : O)
    (c : ∀ n : ℕ, Child (r248Arity (path n))) (z : ℂ) :
    Tendsto (fun n => tap p n (2*clock (Real.pi-Real.pi/4) n) (c n) z) atTop
        (𝓝 ((total z - phaseProduct z)/2)) := by
    have hpos : 0 ≤ Real.pi-Real.pi/4 := by linarith [Real.pi_pos]
    have hv : (Real.cos (Real.pi-Real.pi/4)*z.re + Real.sin (Real.pi-Real.pi/4)*z.im)^2 =
            (total z - phaseProduct z)/2 := by
        rw [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
        unfold total phaseProduct
        have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
        calc
            _ = (Real.sqrt 2)^2 * (z.re-z.im)^2 / 4 := by ring
            _ = _ := by rw [h]; ring
    rw [← hv]
    exact tap_limit p c (Real.pi-Real.pi/4) hpos z

theorem unknown_total_two_limit_taps_fail :
    ∃ z w : ℂ, z.re^2 = w.re^2 ∧
        (total z + phaseProduct z)/2 = (total w + phaseProduct w)/2 ∧ total z ≠ total w := by
    refine ⟨⟨1, 0⟩, ⟨1, -2⟩, rfl, ?_, ?_⟩ <;>
        norm_num [total, phaseProduct]

theorem three_taps_without_total (z w : ℂ) (h0 : z.re^2 = w.re^2)
    (hp : (total z + phaseProduct z)/2 = (total w + phaseProduct w)/2)
    (hm : (total z - phaseProduct z)/2 = (total w - phaseProduct w)/2) :
    z = w ∨ z = -w := by
    apply projective_coordinates_fibre
    · have hE : total z = total w := by linarith only [hp, hm]
      unfold total at hE
      unfold contrast
      linarith only [hE, h0]
    · linarith only [hp, hm]

theorem paired_tap_phase_noise (E r δ₁ δ₂ ε : ℝ)
    (h₁ : |δ₁| ≤ ε) (h₂ : |δ₂| ≤ ε) :
    |(((E+r)/2+δ₁)-((E-r)/2+δ₂))-r| ≤ 2*ε := by
    have h : (((E+r)/2+δ₁)-((E-r)/2+δ₂))-r = δ₁-δ₂ := by ring
    rw [h]
    have htri := abs_sub (δ₁) (δ₂)
    linarith only [htri,h₁,h₂]

theorem quarter_gain_eventually :
    ∀ᶠ n : ℕ in atTop,
        (1:ℝ)/2 < 2*(adjacentResponse n ^ (2*clock (Real.pi/4) n)).re *
            (-(adjacentResponse n ^ (2*clock (Real.pi/4) n)).im) := by
    let t := Real.pi/4
    let u : ℂ := Complex.exp ((↑(-t):ℂ)*Complex.I)
    have h : Tendsto (fun n => adjacentResponse n ^ (2*clock t n)) atTop (𝓝 u) :=
        adjacent_continuous_flow t (by unfold t; positivity)
    have ha := (Complex.continuous_re.tendsto u).comp h
    have hb := ((Complex.continuous_im.tendsto u).comp h).neg
    have htwo : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have hg := (htwo.mul ha).mul hb
    have hu : 2*u.re*(-u.im) = 1 := by
        unfold u t
        rw [Complex.exp_mul_I, Complex.add_re, Complex.add_im]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
            sub_zero, add_zero, zero_add, mul_one, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
            Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.cos_neg, Real.sin_neg, neg_neg]
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
        have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
        calc
            _ = (Real.sqrt 2)^2/2 := by ring
            _ = 1 := by rw [hsq]; norm_num
    rw [hu] at hg
    exact hg.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))


theorem three_finite_taps (p : O) (n m k : ℕ)
    (c : Child (r248Arity (path n))) (z w : ℂ)
    (g : let a := (adjacentResponse n ^ m).re
         let b := -(adjacentResponse n ^ m).im
         let d := (adjacentResponse n ^ k).re
         let e := -(adjacentResponse n ^ k).im
         b*e*(b*d-a*e) ≠ 0)
    (h₀ : tap p n 0 c z = tap p n 0 c w)
    (h₁ : tap p n m c z = tap p n m c w)
    (h₂ : tap p n k c z = tap p n k c w) :
    z = w ∨ z = -w := by
    let a := (adjacentResponse n ^ m).re
    let b := -(adjacentResponse n ^ m).im
    let d := (adjacentResponse n ^ k).re
    let e := -(adjacentResponse n ^ k).im
    change b*e*(b*d-a*e) ≠ 0 at g
    simp only [tap, observed_exact, pow_zero, one_mul, Complex.mul_re] at h₀ h₁ h₂
    have hu : (a*z.re+b*z.im)^2 = (a*w.re+b*w.im)^2 := by
        unfold a b
        simpa only [neg_mul, ← sub_eq_add_neg] using h₁
    have hv : (d*z.re+e*z.im)^2 = (d*w.re+e*w.im)^2 := by
        unfold d e
        simpa only [neg_mul, ← sub_eq_add_neg] using h₂
    have hy : z.im^2 = w.im^2 := by
        apply mul_left_cancel₀ g
        linear_combination d*e*hu - a*b*hv - (d*e*a^2-a*b*d^2)*h₀
    have hr : phaseProduct z = phaseProduct w := by
        apply mul_left_cancel₀ g
        unfold phaseProduct
        linear_combination b^2*hv - e^2*hu - (b^2*d^2-e^2*a^2)*h₀
    exact projective_coordinates_fibre z w (by unfold contrast; rw [h₀, hy]) hr


theorem adjacent_gain_nonzero (n : ℕ) :
    (adjacentResponse n).re ≠ 0 ∧ (adjacentResponse n).im ≠ 0 := by
    have hl : 0 < adjacentLambda n := by unfold adjacentLambda; positivity
    have hu : adjacentLambda n ≤ 1/4 := by
        unfold adjacentLambda
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ),
            mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (n:ℝ))]
    have hpos : 0 < (1-adjacentLambda n)*adjacentLambda n :=
        mul_pos (by linarith only [hu]) hl
    unfold adjacentResponse
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]
    exact ⟨by linarith only [hu], (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)).ne'⟩

theorem first_three_taps_projective_fibre (p : O) (n : ℕ)
    (c : Child (r248Arity (path n))) (z w : ℂ)
    (h₀ : tap p n 0 c z = tap p n 0 c w)
    (h₁ : tap p n 1 c z = tap p n 1 c w)
    (h₂ : tap p n 2 c z = tap p n 2 c w) : z = w ∨ z = -w := by
    apply three_finite_taps p n 1 2 c z w _ h₀ h₁ h₂
    dsimp only
    rw [pow_one, pow_two, Complex.mul_re, Complex.mul_im]
    let a := (adjacentResponse n).re
    let b := (adjacentResponse n).im
    have h : a^2+b^2=1 := by
        simpa only [a, b, pow_one] using delayed_rotation_norm n 1
    have h' :
        (-b) * (-(a*b+b*a)) * ((-b)*(a*a-b*b)-a*(-(a*b+b*a))) =
            2*a*b^3 := by
        linear_combination 2*a*b^3*h
    rw [h']
    obtain ⟨ha,hb⟩ := adjacent_gain_nonzero n
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero _ hb)


end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.equal_taps_equal_projective
#print axioms CNNA.FoilClassical.quarter_tap_limit
#print axioms CNNA.FoilClassical.quarter_read_noise
#print axioms CNNA.FoilClassical.tap_is_native
#print axioms CNNA.FoilClassical.two_taps_projective_fibre
#print axioms CNNA.FoilClassical.complementary_quarter_tap_limit
#print axioms CNNA.FoilClassical.unknown_total_two_limit_taps_fail
#print axioms CNNA.FoilClassical.three_taps_without_total
#print axioms CNNA.FoilClassical.paired_tap_phase_noise
#print axioms CNNA.FoilClassical.quarter_gain_eventually
#print axioms CNNA.FoilClassical.three_finite_taps
#print axioms CNNA.FoilClassical.first_three_taps_projective_fibre
#print axioms CNNA.FoilClassical.projective_circle
#print axioms CNNA.FoilClassical.initial_tap
#print axioms CNNA.FoilClassical.delayed_tap
#print axioms CNNA.FoilClassical.tap_limit
#print axioms CNNA.FoilClassical.projective_coordinates_fibre
#print axioms CNNA.FoilClassical.delayed_rotation_norm
#print axioms CNNA.FoilClassical.adjacent_gain_nonzero
