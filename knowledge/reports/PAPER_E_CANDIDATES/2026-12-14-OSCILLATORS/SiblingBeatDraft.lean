import FoilCandidate.FoilSemiclassicalOscillator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

open Filter Topology
namespace CNNA.FoilClassical

noncomputable section

def ewBeatArity (r n : ℕ) : ℝ := (n : ℝ)+(r : ℝ)+2

def ewBeatContrastRoot (r n : ℕ) : ℝ := 1/ewBeatArity r n

def ewBeatCollectiveRoot (r n : ℕ) : ℝ :=
    Real.sqrt (1-(r : ℝ)/ewBeatArity r n)/ewBeatArity r n

def ewBeatAngle (r n : ℕ) : ℝ :=
    2*(Real.arcsin (ewBeatContrastRoot r n)-Real.arcsin (ewBeatCollectiveRoot r n))

private theorem ew_beat_arity_pos (r n : ℕ) : 0 < ewBeatArity r n := by
  unfold ewBeatArity
  positivity

private theorem ew_beat_sqrt_arg (r n : ℕ) : 0 ≤ 1-(r : ℝ)/ewBeatArity r n := by
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (ew_beat_arity_pos r n),one_mul]
  unfold ewBeatArity
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem ff_ew_beat_root_exact (r n : ℕ) :
    (ewBeatArity r n)^2*(ewBeatContrastRoot r n-ewBeatCollectiveRoot r n) =
      (r : ℝ)/(1+Real.sqrt (1-(r : ℝ)/ewBeatArity r n)) := by
  let p := ewBeatArity r n
  let s := Real.sqrt (1-(r : ℝ)/p)
  have hp : p ≠ 0 := (ew_beat_arity_pos r n).ne'
  have hs : 1+s ≠ 0 := by
    unfold s
    positivity
  have hsq : s^2 = 1-(r : ℝ)/p := Real.sq_sqrt (ew_beat_sqrt_arg r n)
  change p^2*(1/p-s/p) = (r : ℝ)/(1+s)
  calc
    _ = p*(1-s) := by field_simp [hp] <;> ring
    _ = _ := by
      apply (eq_div_iff hs).mpr
      calc
        p*(1-s)*(1+s) = p*(1-s^2) := by ring
        _ = p*(1-(1-(r : ℝ)/p)) := by rw [hsq]
        _ = (r : ℝ) := by field_simp [hp] <;> ring

private theorem ew_beat_inv_limit (r : ℕ) :
    Tendsto (fun n : ℕ => (ewBeatArity r n)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)+((r : ℝ)+2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp h
  simpa only [Function.comp_apply,ewBeatArity,add_assoc] using hi

private theorem ew_beat_sqrt_limit (r : ℕ) :
    Tendsto (fun n : ℕ => Real.sqrt (1-(r : ℝ)/ewBeatArity r n)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (r : ℝ))).mul (ew_beat_inv_limit r)
  rw [mul_zero] at h
  have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sqrt
  simpa only [div_eq_mul_inv,sub_zero,Real.sqrt_one] using hs

theorem ff_ew_beat_root_limit (r : ℕ) :
    Tendsto (fun n : ℕ => (ewBeatArity r n)^2*
      (ewBeatContrastRoot r n-ewBeatCollectiveRoot r n)) atTop (𝓝 ((r : ℝ)/2)) := by
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add (ew_beat_sqrt_limit r)
  have h := (tendsto_const_nhds (x := (r : ℝ))).div hden (by norm_num)
  rw [show (1:ℝ)+1=2 by norm_num] at h
  exact h.congr (fun n => (ff_ew_beat_root_exact r n).symm)

private theorem ew_beat_roots_limit (r : ℕ) :
    Tendsto (ewBeatContrastRoot r) atTop (𝓝 0) ∧
      Tendsto (ewBeatCollectiveRoot r) atTop (𝓝 0) := by
  constructor
  · simpa only [ewBeatContrastRoot,one_div] using ew_beat_inv_limit r
  · have h := (ew_beat_sqrt_limit r).mul (ew_beat_inv_limit r)
    simpa only [ewBeatCollectiveRoot,div_eq_mul_inv,mul_zero] using h

private theorem ew_beat_roots_ne (r n : ℕ) (hr : 0 < r) :
    ewBeatContrastRoot r n - ewBeatCollectiveRoot r n ≠ 0 := by
  intro hz
  have h := ff_ew_beat_root_exact r n
  rw [hz,mul_zero] at h
  have hp : (0 : ℝ) < (r : ℝ)/(1+Real.sqrt (1-(r : ℝ)/ewBeatArity r n)) := by
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    exact div_pos hr' (by positivity)
  exact (ne_of_gt hp) h.symm

theorem ff_ew_beat_arcsin_slope (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ =>
      (Real.arcsin (ewBeatContrastRoot r n)-Real.arcsin (ewBeatCollectiveRoot r n)) /
      (ewBeatContrastRoot r n-ewBeatCollectiveRoot r n)) atTop (𝓝 1) := by
  have hd : HasStrictDerivAt Real.arcsin 1 (0 : ℝ) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,Real.sqrt_one,div_one]
      using (Real.hasStrictDerivAt_arcsin (x := 0) (by norm_num) (by norm_num))
  change HasDerivAtFilter Real.arcsin 1 (𝓝 ((0:ℝ),(0:ℝ))) at hd
  have h := (hasDerivAtFilter_iff_tendsto.mp hd).comp
    ((ew_beat_roots_limit r).1.prodMk_nhds (ew_beat_roots_limit r).2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine h.congr (fun n => ?_)
  dsimp only [Function.comp_apply,Prod.fst,Prod.snd]
  rw [smul_eq_mul,mul_one]
  let u := ewBeatContrastRoot r n
  let v := ewBeatCollectiveRoot r n
  have hn : u-v ≠ 0 := ew_beat_roots_ne r n hr
  change ‖u-v‖⁻¹*‖Real.arcsin u-Real.arcsin v-(u-v)‖ =
    ‖(Real.arcsin u-Real.arcsin v)/(u-v)-1‖
  rw [show (Real.arcsin u-Real.arcsin v)/(u-v)-1 =
      (Real.arcsin u-Real.arcsin v-(u-v))/(u-v) by field_simp [hn] <;> ring,
      norm_div,div_eq_mul_inv,mul_comm]

theorem ff_ew_sibling_slow_beat (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (ewBeatArity r n)^2*ewBeatAngle r n)
      atTop (𝓝 (r : ℝ)) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).mul
    ((ff_ew_beat_root_limit r).mul (ff_ew_beat_arcsin_slope r hr))
  rw [mul_one,show (2:ℝ)*((r:ℝ)/2)=(r:ℝ) by ring] at h
  refine h.congr (fun n => ?_)
  dsimp only [Pi.mul_apply,Pi.div_apply,ewBeatAngle]
  field_simp [ew_beat_roots_ne r n hr] <;> ring

theorem ff_ew_sibling_fast_beat_vanishes (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => ewBeatArity r n*ewBeatAngle r n) atTop (𝓝 0) := by
  have h := (ff_ew_sibling_slow_beat r hr).mul (ew_beat_inv_limit r)
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  dsimp only [Pi.mul_apply]
  field_simp [(ew_beat_arity_pos r n).ne'] <;> ring

end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.ff_ew_beat_root_exact
#print axioms CNNA.FoilClassical.ff_ew_beat_root_limit
#print axioms CNNA.FoilClassical.ff_ew_beat_arcsin_slope
#print axioms CNNA.FoilClassical.ff_ew_sibling_slow_beat
#print axioms CNNA.FoilClassical.ff_ew_sibling_fast_beat_vanishes
