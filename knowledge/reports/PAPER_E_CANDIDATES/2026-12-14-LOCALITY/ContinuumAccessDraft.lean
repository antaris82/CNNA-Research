import FoilCandidate.FoilSemiclassicalOscillator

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
    refine ⟨rfl,rfl,?_⟩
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

end

end CNNA.FoilClassical
