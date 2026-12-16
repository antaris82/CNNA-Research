import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.Norm
-- CL-64 (claim 2c026d541cf14341913ade1eb01aa002): accepted candidate CayleyBound.lean, body verbatim; integrated as comparison module Bridge.TimeRefinement.CayleyBound.
-- No import line was renamed; all other lines are unchanged.

namespace CNNA.P72

noncomputable def axis (u : ℝ) : ℂ := (u : ℂ) * Complex.I

private theorem norm_axis (u : ℝ) : ‖axis u‖ = |u| := by
    simp [axis, Real.norm_eq_abs]

private theorem den_norm_sq (u : ℝ) : ‖(1 : ℂ) + axis u‖ ^ 2 = 1 + u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [axis, Complex.mul_re, Complex.mul_im, pow_two]

private theorem num_norm_sq (u : ℝ) : ‖(1 : ℂ) - axis u‖ ^ 2 = 1 + u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [axis, Complex.mul_re, Complex.mul_im, pow_two]

private theorem den_ne (u : ℝ) : (1 : ℂ) + axis u ≠ 0 := by
    intro h
    have e := den_norm_sq u
    rw [h, norm_zero] at e
    nlinarith [sq_nonneg u]

noncomputable def cayley (u : ℝ) : ℂ := (1 - axis u) / (1 + axis u)

theorem cayley_zero : cayley 0 = 1 := by simp [cayley, axis]

theorem norm_cayley (u : ℝ) : ‖cayley u‖ = 1 := by
    have he : ‖(1 : ℂ) - axis u‖ = ‖(1 : ℂ) + axis u‖ := by
        have h := (num_norm_sq u).trans (den_norm_sq u).symm
        nlinarith [norm_nonneg ((1 : ℂ) - axis u), norm_nonneg ((1 : ℂ) + axis u)]
    rw [cayley, norm_div, he, div_self (norm_ne_zero_iff.mpr (den_ne u))]

theorem doubling_formula (u : ℝ) :
    cayley (2*u) - cayley u ^ 2 =
        4 * (u : ℂ)^3 * Complex.I / ((1 + axis (2*u)) * (1 + axis u)^2) := by
    unfold cayley
    field_simp [den_ne]
    have h : axis (2*u) = 2 * axis u := by push_cast [axis]; ring
    rw [h]
    unfold axis
    linear_combination (-4 * (u : ℂ)^3 * Complex.I) * Complex.I_sq

theorem doubling_norm_sq (u : ℝ) :
    ‖cayley (2*u) - cayley u ^ 2‖ ^ 2 =
        16*(u^2)^3 / ((1+4*u^2)*(1+u^2)^2) := by
    rw [doubling_formula, norm_div, div_pow, norm_mul, norm_mul, norm_pow,
        Complex.norm_I, mul_one, norm_mul, norm_pow, mul_pow, mul_pow,
        den_norm_sq,
        den_norm_sq, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ‖(4:ℂ)‖ = 4 := Complex.norm_ofNat 4
    rw [h4]
    norm_num only [Nat.reduceMul]
    have h : (|u| ^ 3) ^ 2 = (u^2)^3 := by
        rw [← pow_mul, show 3*2 = 2*3 by decide, pow_mul, sq_abs]
    rw [h]
    ring

theorem doubling_cubic (u : ℝ) :
    ‖cayley (2*u) - cayley u ^ 2‖ ≤ 4 * |u|^3 := by
    rw [doubling_formula, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ‖(4:ℂ)‖ = 4 := Complex.norm_ofNat 4
    rw [h4, norm_mul, norm_pow, den_norm_sq]
    have h : 1 ≤ ‖(1 : ℂ) + axis (2*u)‖ := by
        nlinarith [den_norm_sq (2*u), sq_nonneg (2*u), norm_nonneg ((1 : ℂ) + axis (2*u))]
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le h (by nlinarith [sq_nonneg u] : 1 ≤ 1 + u^2))

end CNNA.P72
