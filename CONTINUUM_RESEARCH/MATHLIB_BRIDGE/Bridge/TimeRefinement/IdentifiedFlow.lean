import Bridge.TimeRefinement.ActualCompletion
import Mathlib.Analysis.Calculus.Deriv.Slope
-- CL-64 (claim 2c026d541cf14341913ade1eb01aa002): accepted candidate IdentifiedFlow.lean, body verbatim; integrated as comparison module Bridge.TimeRefinement.IdentifiedFlow.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open Filter
open scoped Topology

namespace CNNA.P72

private theorem cayley_exp (u : ℝ) :
    cayley u = Complex.exp ((↑(-(2*Real.arctan u)) : ℂ) * Complex.I) := by
    rw [cayley_rectangular, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_two_mul', Real.sin_two_mul,
        Real.cos_arctan, Real.sin_arctan]
    have hn : (0:ℝ) < 1+u^2 := by positivity
    have hs : √(1+u^2)^2 = 1+u^2 := Real.sq_sqrt hn.le
    have hd : √(1+u^2) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    have hcos : (1 / √(1+u^2))^2 - (u / √(1+u^2))^2 = (1-u^2)/(1+u^2) := by
        rw [div_pow, div_pow, one_pow, hs, sub_div]
    have hsin : 2*(u / √(1+u^2))*(1 / √(1+u^2)) = (2*u)/(1+u^2) := by
        rw [mul_assoc, div_mul_div_comm, ← pow_two, hs, mul_one, mul_div_assoc]
    rw [hcos, hsin, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

private theorem dyadic_argument (v : ℝ) (hv : v ≠ 0) :
    Tendsto (fun j : ℕ => -(2*(2:ℝ)^j) * Real.arctan (v/(2*(2:ℝ)^j))) atTop (𝓝 (-v)) := by
    let u (j : ℕ) := v/(2*(2:ℝ)^j)
    have hpow : Tendsto (fun j : ℕ => 2*(2:ℝ)^j) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop (by norm_num)
    have hu : Tendsto u atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp hpow).const_mul v
        simpa only [u, Function.comp_def, div_eq_mul_inv, mul_zero] using h
    have hn (j : ℕ) : u j ≠ 0 := div_ne_zero hv (by positivity)
    have hd : HasDerivAt Real.arctan 1 0 := by
        simpa using Real.hasDerivAt_arctan 0
    have hwithin : Tendsto u atTop (𝓝[≠] (0:ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hu, .of_forall hn⟩
    have hh := ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hwithin).const_mul (-v)
    rw [mul_one] at hh
    refine hh.congr' (.of_forall fun j => ?_)
    change (-v) * ((u j)⁻¹ * (Real.arctan (0 + u j) - Real.arctan 0)) = _
    rw [zero_add, Real.arctan_zero, sub_zero, ← mul_assoc]
    have he : (-v) * (u j)⁻¹ = -(2*(2:ℝ)^j) := by
        change (-v) * (v/(2*(2:ℝ)^j))⁻¹ = _
        rw [inv_div]
        field_simp [hv]
    rw [he]

theorem phase_exp (v : ℝ) : phase v = Complex.exp ((↑(-v) : ℂ)*Complex.I) := by
    by_cases hv : v = 0
    · simp [hv, phase_zero]
    have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (dyadic_argument v hv)).mul_const Complex.I)
    have he := Complex.continuous_exp.continuousAt.tendsto.comp h
    apply tendsto_nhds_unique (dyadic_tendsto v)
    refine he.congr' (.of_forall fun j => ?_)
    dsimp only [Function.comp_def, dyadic]
    rw [cayley_exp, ← Complex.exp_nat_mul]
    push_cast
    ring_nf

theorem flow_apply_exp {I : Type*} (w : I → ℝ) (t : ℝ) (x : EnergySpace I) (i : I) :
    flow w t x i = Complex.exp ((↑(-(t*w i)) : ℂ) * Complex.I) * x i := by
    rw [flow, diagonal_apply, phase_exp]

theorem flow_preserves_energy {I : Type*} (w : I → ℝ) (t : ℝ) (x : EnergySpace I) :
    ‖flow w t x‖ = ‖x‖ := diagonal_isometry _ _ _

theorem flow_zero {I : Type*} (w : I → ℝ) (x : EnergySpace I) : flow w 0 x = x := by
    ext i
    rw [flow_apply_exp]
    simp only [zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]

theorem flow_add {I : Type*} (w : I → ℝ) (t s : ℝ) (x : EnergySpace I) :
    flow w (t+s) x = flow w t (flow w s x) := by
    ext i
    rw [flow_apply_exp, flow_apply_exp, flow_apply_exp, ← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf

end CNNA.P72
