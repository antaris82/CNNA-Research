import Mathlib

namespace CNNA.PaperFSampling

open Filter
open scoped Topology BigOperators

def responseWeight (z : ℂ) : ℝ := (1 + (z^2).im)/2

theorem rotating_register_weight (z : ℂ) (h : z.re^2+z.im^2 = 1) :
    responseWeight z = (z.re+z.im)^2/2 := by
  unfold responseWeight
  rw [pow_two, Complex.mul_im]
  nlinarith only [h]

theorem finite_weighted_response (L : Finset ℕ) (mass : ℕ → ℝ) (z : ℕ → ℂ)
    (hm : ∑ k ∈ L, mass k = 1) :
    ∑ k ∈ L, mass k * responseWeight (z k) =
      (1 + (∑ k ∈ L, (mass k : ℂ) * (z k)^2).im)/2 := by
  have hi : (∑ k ∈ L, (mass k : ℂ) * (z k)^2).im =
      ∑ k ∈ L, mass k * ((z k)^2).im := by
    change Complex.imAddGroupHom (∑ k ∈ L, (mass k : ℂ) * (z k)^2) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Complex.imAddGroupHom_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, add_zero]
  rw [hi]
  unfold responseWeight
  calc
    _ = ∑ k ∈ L, (mass k + mass k * ((z k)^2).im)/2 := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hm]

def outletMoment (r : ℝ) (z : ℂ) : ℂ :=
  ((1-r : ℝ) : ℂ) / (1 - (r : ℂ)*z^2)

theorem outletMoment_from_scaled_coefficients
    (scale survival : ℕ → ℝ) (phase : ℕ → ℂ)
    (hscale : ∀ n, scale n ≠ 0)
    (hn : Tendsto (fun n => (scale n : ℂ)*((1-survival n : ℝ) : ℂ)) atTop (𝓝 16))
    (hd : Tendsto (fun n => (scale n : ℂ)*(1-(survival n : ℂ)*(phase n)^2))
      atTop (𝓝 (16-8*Complex.I))) :
    Tendsto (fun n => outletMoment (survival n) (phase n))
      atTop (𝓝 (16/(16-8*Complex.I))) := by
  have hnonzero : (16-8*Complex.I : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  have h := hn.div hd hnonzero
  refine h.congr (fun n => ?_)
  unfold outletMoment
  exact mul_div_mul_left _ _ (by exact_mod_cast hscale n)

theorem outletComparisonValue : responseWeight 1 = 1/2 ∧
    (1+(16/(16-8*Complex.I) : ℂ).im)/2 = (7:ℝ)/10 := by
  constructor
  · norm_num [responseWeight]
  · norm_num [Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

#print axioms rotating_register_weight
#print axioms finite_weighted_response
#print axioms outletMoment_from_scaled_coefficients
#print axioms outletComparisonValue

end CNNA.PaperFSampling
