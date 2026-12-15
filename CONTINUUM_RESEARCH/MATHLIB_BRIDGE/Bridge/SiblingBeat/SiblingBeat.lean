import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
-- CL-95 (claim 1fcb5aa780774077b5c8e3ccafc98b91): accepted candidate SiblingBeat.lean, body verbatim; integrated as comparison module Bridge.SiblingBeat.SiblingBeat.
-- No import line was renamed; all other lines are unchanged.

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
    _ = p*(1-s) := by field_simp [hp]
    _ = _ := by
      apply (eq_div_iff hs).mpr
      calc
        p*(1-s)*(1+s) = p*(1-s^2) := by ring
        _ = p*(1-(1-(r : ℝ)/p)) := by rw [hsq]
        _ = (r : ℝ) := by field_simp [hp]; ring

private theorem ew_beat_inv_limit (r : ℕ) :
    Tendsto (fun n : ℕ => (ewBeatArity r n)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)+((r : ℝ)+2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp h
  change Tendsto (fun n : ℕ => ((n : ℝ) + ((r : ℝ) + 2))⁻¹) atTop (𝓝 0) at hi
  simpa only [ewBeatArity,add_assoc] using hi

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
  · change Tendsto (fun n : ℕ => 1 / ewBeatArity r n) atTop (𝓝 0)
    simpa only [one_div] using ew_beat_inv_limit r
  · have h := (ew_beat_sqrt_limit r).mul (ew_beat_inv_limit r)
    change Tendsto (fun n : ℕ => Real.sqrt (1 - (r : ℝ) / ewBeatArity r n) / ewBeatArity r n) atTop (𝓝 0)
    simpa only [div_eq_mul_inv,mul_zero] using h

private theorem ew_beat_roots_ne (r n : ℕ) (hr : 0 < r) :
    ewBeatContrastRoot r n - ewBeatCollectiveRoot r n ≠ 0 := by
  intro hz
  have h := ff_ew_beat_root_exact r n
  rw [hz,mul_zero] at h
  have hp : (0 : ℝ) < (r : ℝ)/(1+Real.sqrt (1-(r : ℝ)/ewBeatArity r n)) := by
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    exact div_pos hr' (by positivity)
  exact (ne_of_gt hp) h.symm

theorem ff_ew_arcsin_moving_pair (u v : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hne : ∀ n : ℕ, u n - v n ≠ 0) :
    Tendsto (fun n => (Real.arcsin (u n) - Real.arcsin (v n)) / (u n - v n))
      atTop (𝓝 1) := by
  have hd : HasStrictDerivAt Real.arcsin 1 (0 : ℝ) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,Real.sqrt_one,div_one]
      using (Real.hasStrictDerivAt_arcsin (x := 0) (by norm_num) (by norm_num))
  change HasDerivAtFilter Real.arcsin 1 (𝓝 ((0:ℝ),(0:ℝ))) at hd
  have h := (hasDerivAtFilter_iff_tendsto.mp hd).comp (hu.prodMk_nhds hv)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine h.congr (fun n => ?_)
  dsimp only [Function.comp_apply,Prod.fst,Prod.snd]
  rw [smul_eq_mul,mul_one]
  rw [show (Real.arcsin (u n) - Real.arcsin (v n)) / (u n - v n) - 1 =
      (Real.arcsin (u n) - Real.arcsin (v n) - (u n - v n))/(u n - v n)
      by field_simp [hne n], norm_div, div_eq_mul_inv, mul_comm]

theorem ff_ew_beat_arcsin_slope (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ =>
      (Real.arcsin (ewBeatContrastRoot r n)-Real.arcsin (ewBeatCollectiveRoot r n)) /
      (ewBeatContrastRoot r n-ewBeatCollectiveRoot r n)) atTop (𝓝 1) :=
  ff_ew_arcsin_moving_pair _ _ (ew_beat_roots_limit r).1 (ew_beat_roots_limit r).2
    (fun n => ew_beat_roots_ne r n hr)

theorem ff_ew_sibling_slow_beat (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (ewBeatArity r n)^2*ewBeatAngle r n)
      atTop (𝓝 (r : ℝ)) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).mul
    ((ff_ew_beat_root_limit r).mul (ff_ew_beat_arcsin_slope r hr))
  rw [mul_one,show (2:ℝ)*((r:ℝ)/2)=(r:ℝ) by ring] at h
  refine h.congr (fun n => ?_)
  dsimp only [Pi.mul_apply,Pi.div_apply,ewBeatAngle]
  field_simp [ew_beat_roots_ne r n hr]

theorem ff_ew_sibling_fast_beat_vanishes (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => ewBeatArity r n*ewBeatAngle r n) atTop (𝓝 0) := by
  have h := (ff_ew_sibling_slow_beat r hr).mul (ew_beat_inv_limit r)
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  field_simp [(ew_beat_arity_pos r n).ne']


theorem ff_ew_sibling_floor_phase (r : ℕ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ =>
      (⌊t * (ewBeatArity r n)^2⌋₊ : ℝ) * ewBeatAngle r n)
      atTop (𝓝 (t * (r : ℝ))) := by
  let p := ewBeatArity r
  let gap := ewBeatAngle r
  let N := fun n => (⌊t * (p n)^2⌋₊ : ℝ)
  have hi := ew_beat_inv_limit r
  have hi2 : Tendsto (fun n => ((p n)⁻¹)^2) atTop (𝓝 0) := by
    have hh := hi.pow 2
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  have hlow : Tendsto (fun n => t - ((p n)⁻¹)^2) atTop (𝓝 t) := by
    have hh := (tendsto_const_nhds (x := t)).sub hi2
    simpa only [sub_zero] using hh
  have hc : Tendsto (fun n => N n / (p n)^2) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => by
        have hp : (p n)^2 > 0 := pow_pos (ew_beat_arity_pos r n) _
        apply (le_div_iff₀ hp).mpr
        have hf := Nat.lt_floor_add_one (t * (p n)^2)
        change t * (p n)^2 < N n + 1 at hf
        have hn : p n ≠ 0 := (ew_beat_arity_pos r n).ne'
        have he : (t - ((p n)⁻¹)^2) * (p n)^2 = t * (p n)^2 - 1 := by
          field_simp [hn]
        rw [he]
        linarith)
      (fun n => by
        apply (div_le_iff₀ (pow_pos (ew_beat_arity_pos r n) 2)).mpr
        exact Nat.floor_le (mul_nonneg ht (sq_nonneg _)))
  have hh := hc.mul (ff_ew_sibling_slow_beat r hr)
  refine hh.congr (fun n => ?_)
  change N n / (p n)^2 * ((p n)^2 * gap n) = N n * gap n
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (ew_beat_arity_pos r n).ne')]

def ewBeatMultiplier (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

theorem ff_ew_sibling_floor_multiplier (r : ℕ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ =>
      ewBeatMultiplier ((⌊t * (ewBeatArity r n)^2⌋₊ : ℝ) * ewBeatAngle r n))
      atTop (𝓝 (ewBeatMultiplier (t * (r : ℝ)))) := by
  have hc : Continuous ewBeatMultiplier :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  exact (hc.tendsto _).comp (ff_ew_sibling_floor_phase r hr t ht)


theorem ff_ew_sibling_positive_density (P d : ℕ → ℝ) (ρ : ℝ)
    (hP : ∀ n, 0 < P n) (hd : ∀ n, 0 < d n ∧ d n ≤ 1)
    (hInv : Tendsto (fun n => (P n)⁻¹) atTop (𝓝 0))
    (hDensity : Tendsto d atTop (𝓝 ρ)) :
    Tendsto (fun n =>
      P n * (2 * (Real.arcsin (1 / P n) - Real.arcsin (Real.sqrt (1 - d n) / P n))))
      atTop (𝓝 (2 * (1 - Real.sqrt (1 - ρ)))) := by
  let s := fun n => Real.sqrt (1 - d n)
  let u := fun n => 1 / P n
  let v := fun n => s n / P n
  have hs : Tendsto s atTop (𝓝 (Real.sqrt (1 - ρ))) :=
    (tendsto_const_nhds.sub hDensity).sqrt
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u,one_div] using hInv
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [v,div_eq_mul_inv,mul_zero] using hs.mul hInv
  have he (n : ℕ) : P n * (u n - v n) = 1 - s n := by
    dsimp only [u,v]
    field_simp [(hP n).ne']
  have hn (n : ℕ) : u n - v n ≠ 0 := by
    intro h
    have hc := he n
    rw [h,mul_zero] at hc
    have ha : s n ^ 2 = 1 - d n :=
      Real.sq_sqrt (sub_nonneg.mpr (hd n).2)
    have hsn : s n = 1 := by linarith
    rw [hsn,one_pow] at ha
    linarith [(hd n).1]
  have hR : Tendsto (fun n => P n * (u n - v n)) atTop (𝓝 (1 - Real.sqrt (1 - ρ))) :=
    (tendsto_const_nhds.sub hs).congr (fun n => (he n).symm)
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
    (hR.mul (ff_ew_arcsin_moving_pair u v hu hv hn))
  rw [mul_one] at h
  refine h.congr (fun n => ?_)
  field_simp [hn n]; ring

theorem ff_ew_sibling_full_boundary (P : ℝ) :
    Real.sqrt (1 - (1 : ℝ)) / P = 0 := by
  rw [sub_self, Real.sqrt_zero, zero_div]


theorem ff_ew_sibling_angle_matrix (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) :
    Real.cos (2 * Real.arcsin (Real.sqrt l)) = 1 - 2*l ∧
    Real.sin (2 * Real.arcsin (Real.sqrt l)) = 2 * Real.sqrt l * Real.sqrt (1-l) := by
  have hs : Real.sqrt l ≤ 1 := by
    have hh := Real.sqrt_le_sqrt hu
    rwa [Real.sqrt_one] at hh
  have ht := Real.sin_arcsin (show (-1:ℝ) ≤ Real.sqrt l from (by norm_num : (-1:ℝ) ≤ 0).trans (Real.sqrt_nonneg l)) hs
  constructor
  · rw [Real.cos_two_mul_eq_one_sub,ht,Real.sq_sqrt hl]
  · rw [Real.sin_two_mul,ht,Real.cos_arcsin,Real.sq_sqrt hl]

theorem ff_ew_relative_signed_powers (s : ℂ) (hs : s ≠ 0) (a b : ℝ) (N : ℕ) :
    (s * ewBeatMultiplier a)^N / (s * ewBeatMultiplier b)^N =
      ewBeatMultiplier ((N : ℝ) * (a-b)) := by
  unfold ewBeatMultiplier
  rw [mul_pow,mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs),
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_sub,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sub]
  congr 1
  ring

theorem ff_ew_sibling_doubled_floor_phase (r : ℕ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ =>
      (⌊t * (ewBeatArity r n)^2⌋₊ : ℝ) * (2 * ewBeatAngle r n))
      atTop (𝓝 (2 * (t * (r : ℝ)))) := by
  have hh := (ff_ew_sibling_floor_phase r hr t ht).const_mul 2
  exact hh.congr (fun n => by ring)

end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.ff_ew_beat_root_exact
#print axioms CNNA.FoilClassical.ff_ew_beat_root_limit
#print axioms CNNA.FoilClassical.ff_ew_beat_arcsin_slope
#print axioms CNNA.FoilClassical.ff_ew_sibling_slow_beat
#print axioms CNNA.FoilClassical.ff_ew_sibling_fast_beat_vanishes

#print axioms CNNA.FoilClassical.ff_ew_sibling_floor_phase
#print axioms CNNA.FoilClassical.ff_ew_sibling_floor_multiplier

#print axioms CNNA.FoilClassical.ff_ew_arcsin_moving_pair
#print axioms CNNA.FoilClassical.ff_ew_sibling_positive_density
#print axioms CNNA.FoilClassical.ff_ew_sibling_full_boundary

#print axioms CNNA.FoilClassical.ff_ew_sibling_angle_matrix
#print axioms CNNA.FoilClassical.ff_ew_relative_signed_powers

#print axioms CNNA.FoilClassical.ff_ew_sibling_doubled_floor_phase
