import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Phase3_0212.CL104Outlet
import Bridge.RealEvaluation
import FoilCandidate.FoilFlowBridge

namespace CNNA.PaperFSampling

open Filter
open scoped Topology BigOperators

noncomputable section

def responseWeight (z : ℂ) : ℝ := (1 + (z^2).im)/2

def complementaryWeight (z : ℂ) : ℝ := (1 - (z^2).im)/2

theorem rotating_register_weight (z : ℂ) (h : z.re^2+z.im^2 = 1) :
    responseWeight z = (z.re+z.im)^2/2 := by
  unfold responseWeight
  rw [pow_two, Complex.mul_im]
  nlinarith only [h]

theorem rotating_complementary_weight (z : ℂ) (h : z.re^2+z.im^2 = 1) :
    complementaryWeight z = (z.re-z.im)^2/2 := by
  unfold complementaryWeight
  rw [pow_two, Complex.mul_im]
  nlinarith only [h]

theorem register_quadratic_pythagoras (x y : ℝ) :
    (x+y)^2/2 + (x-y)^2/2 = x^2+y^2 := by
  ring

theorem finite_weighted_response_unnormalized (L : Finset ℕ) (mass : ℕ → ℝ) (z : ℕ → ℂ) :
    ∑ k ∈ L, mass k * responseWeight (z k) =
      ((∑ k ∈ L, mass k) + (∑ k ∈ L, (mass k : ℂ) * (z k)^2).im)/2 := by
  have hi : (∑ k ∈ L, (mass k : ℂ) * (z k)^2).im =
      ∑ k ∈ L, mass k * ((z k)^2).im := by
    change Complex.imAddGroupHom (∑ k ∈ L, (mass k : ℂ) * (z k)^2) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact Complex.im_ofReal_mul (mass k) ((z k)^2)
  rw [hi]
  unfold responseWeight
  calc
    _ = ∑ k ∈ L, (mass k + mass k * ((z k)^2).im)/2 := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]

theorem finite_weighted_response (L : Finset ℕ) (mass : ℕ → ℝ) (z : ℕ → ℂ)
    (hm : ∑ k ∈ L, mass k = 1) :
    ∑ k ∈ L, mass k * responseWeight (z k) =
      (1 + (∑ k ∈ L, (mass k : ℂ) * (z k)^2).im)/2 := by
  rw [finite_weighted_response_unnormalized, hm]

theorem finite_weighted_complementary_response (L : Finset ℕ) (mass : ℕ → ℝ) (z : ℕ → ℂ) :
    ∑ k ∈ L, mass k * complementaryWeight (z k) =
      ((∑ k ∈ L, mass k) - (∑ k ∈ L, (mass k : ℂ) * (z k)^2).im)/2 := by
  have htotal : (∑ k ∈ L, mass k * responseWeight (z k)) +
      (∑ k ∈ L, mass k * complementaryWeight (z k)) = ∑ k ∈ L, mass k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold responseWeight complementaryWeight
    ring
  rw [finite_weighted_response_unnormalized] at htotal
  linarith only [htotal]

theorem finite_zero_harmonic_equal_weights (L : Finset ℕ) (mass : ℕ → ℝ) (z : ℕ → ℂ)
    (h : (∑ k ∈ L, (mass k : ℂ) * (z k)^2).im = 0) :
    (∑ k ∈ L, mass k * responseWeight (z k)) = (∑ k ∈ L, mass k)/2 ∧
    (∑ k ∈ L, mass k * complementaryWeight (z k)) = (∑ k ∈ L, mass k)/2 := by
  rw [finite_weighted_response_unnormalized, finite_weighted_complementary_response,
    h, add_zero, sub_zero]
  exact ⟨rfl, rfl⟩

private theorem geometric_prefix {K : Type*} [CommRing K] (q : K) (N : ℕ) :
    (1-q) * (∑ k ∈ Finset.range N, q^k) = 1-q^N := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

def outletMass (r : ℝ) (k : ℕ) : ℝ := (1-r)*r^k

def outletPhase (initial multiplier : ℂ) (k : ℕ) : ℂ := initial * multiplier^k

theorem outlet_mass_prefix (r : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, outletMass r k) = 1-r^N := by
  unfold outletMass
  rw [← Finset.mul_sum]
  exact geometric_prefix r N

theorem outlet_phase_unit (initial multiplier : ℂ) (k : ℕ)
    (hi : Complex.normSq initial = 1) (hz : Complex.normSq multiplier = 1) :
    Complex.normSq (outletPhase initial multiplier k) = 1 := by
  have hp : Complex.normSq (multiplier^k) = 1 := by
    induction k with
    | zero => rw [pow_zero, Complex.normSq_one]
    | succ k ih => rw [pow_succ, Complex.normSq_mul, ih, hz, mul_one]
  unfold outletPhase
  rw [Complex.normSq_mul, hi, hp, mul_one]

def outletFiniteMoment (r : ℝ) (z : ℂ) (N : ℕ) : ℂ :=
  ((1-r : ℝ) : ℂ) * (∑ k ∈ Finset.range N, ((r : ℂ)*z^2)^k)

theorem outlet_phase_moment (r : ℝ) (initial z : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (outletMass r k : ℂ) * (outletPhase initial z k)^2) =
      initial^2 * outletFiniteMoment r z N := by
  unfold outletFiniteMoment
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [outletMass, outletPhase, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow,
    ← pow_mul, Nat.mul_comm k 2, pow_mul z 2 k, mul_pow]
  ring

theorem outlet_finite_moment_factor (r : ℝ) (z : ℂ) (N : ℕ) :
    (1-(r : ℂ)*z^2) * outletFiniteMoment r z N =
      ((1-r : ℝ) : ℂ) * (1-((r : ℂ)*z^2)^N) := by
  let q := (r : ℂ)*z^2
  change (1-q) * (((1-r : ℝ) : ℂ) * (∑ k ∈ Finset.range N, q^k)) = _
  rw [mul_left_comm (1-q), geometric_prefix]

theorem outlet_register_prefix (r : ℝ) (initial z : ℂ) (N : ℕ) :
    let left := ∑ k ∈ Finset.range N, outletMass r k * responseWeight (outletPhase initial z k)
    let right := ∑ k ∈ Finset.range N, outletMass r k * complementaryWeight (outletPhase initial z k)
    let moment := (initial^2 * outletFiniteMoment r z N).im
    left = (1-r^N+moment)/2 ∧ right = (1-r^N-moment)/2 ∧ left+right+r^N = 1 := by
  dsimp only
  have hl := finite_weighted_response_unnormalized (Finset.range N) (outletMass r)
    (outletPhase initial z)
  have hr := finite_weighted_complementary_response (Finset.range N) (outletMass r)
    (outletPhase initial z)
  rw [outlet_mass_prefix, outlet_phase_moment] at hl hr
  exact ⟨hl, hr, by rw [hl, hr]; ring⟩

def outletMoment (r : ℝ) (z : ℂ) : ℂ :=
  ((1-r : ℝ) : ℂ) / (1 - (r : ℂ)*z^2)

theorem outlet_finite_moment_closed (r : ℝ) (z : ℂ) (N : ℕ)
    (hq : 1-(r : ℂ)*z^2 ≠ 0) :
    outletFiniteMoment r z N = outletMoment r z * (1-((r : ℂ)*z^2)^N) := by
  rw [outletMoment, div_mul_eq_mul_div]
  apply (eq_div_iff hq).mpr
  rw [mul_comm (outletFiniteMoment r z N)]
  exact outlet_finite_moment_factor r z N

section NativeOutlet

open LocalStar.Rootless CNNAComparison CNNA.FoilClassical

def nativeOutletSurvival (b : TreeN) : ℝ := realValue (cl104A b)^2

theorem native_outlet_amplitude (n : ℕ) :
    realValue (cl104A (path n)) = 1-8*adjacentLambda n*(1-adjacentLambda n) := by
  rw [cl104_a_closed]
  simp only [real_add, real_neg, real_mul, real_one, real_ofQ, adjacent_lambda_value]
  ring

theorem native_outlet_survival_value (n : ℕ) :
    nativeOutletSurvival (path n) = (1-8*adjacentLambda n*(1-adjacentLambda n))^2 := by
  rw [nativeOutletSurvival, native_outlet_amplitude]

theorem native_outlet_survival_interval (n : ℕ) :
    0 < nativeOutletSurvival (path n) ∧ nativeOutletSurvival (path n) < 1 := by
  let P : ℝ := (n : ℝ)+2
  let lam := adjacentLambda n
  let a := 1-8*lam*(1-lam)
  have hP : 2 ≤ P := by
    unfold P
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hp0 : 0 < P := by linarith only [hP]
  have hlam : lam = (P-1)/P^3 := by
    unfold lam P adjacentLambda
    ring
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos (by linarith only [hP]) (pow_pos hp0 _)
  have hlam8 : lam ≤ 1/8 := by
    rw [hlam, div_le_iff₀ (pow_pos hp0 _)]
    have hfactor : 0 ≤ (P-2)*(P*P+2*P-4) :=
      mul_nonneg (by linarith only [hP]) (by nlinarith only [hP, sq_nonneg P])
    nlinarith only [hfactor]
  have ha0 : 0 < a := by
    unfold a
    nlinarith only [hlam8, mul_pos hlam0 hlam0]
  have ha1 : a < 1 := by
    have hc : 0 < 8*lam*(1-lam) :=
      mul_pos (mul_pos (by norm_num) hlam0) (by linarith only [hlam8])
    unfold a
    linarith only [hc]
  rw [native_outlet_survival_value]
  change 0 < a^2 ∧ a^2 < 1
  constructor
  · exact pow_pos ha0 _
  · have h : 0 < (1-a)*(1+a) :=
      mul_pos (sub_pos.mpr ha1) (by linarith only [ha0])
    nlinarith only [h]

theorem native_outlet_emission_positive (b : TreeN) (j : ℕ) :
    0 < outletMass (nativeOutletSurvival b) j := by
  rw [← path_count b]
  obtain ⟨h0, h1⟩ := native_outlet_survival_interval (count b)
  unfold outletMass
  exact mul_pos (sub_pos.mpr h1) (pow_pos h0 _)

theorem native_outlet_smallest_arity :
    outletMass (nativeOutletSurvival TreeN.zero) 0 = 63/64 ∧
    outletMass (nativeOutletSurvival TreeN.zero) 1 = 63/4096 ∧
    nativeOutletSurvival TreeN.zero ^ 2 = 1/4096 := by
  have hr : nativeOutletSurvival TreeN.zero = 1/64 := by
    change nativeOutletSurvival (path 0) = _
    rw [native_outlet_survival_value]
    norm_num [adjacentLambda]
  norm_num [outletMass, hr]

private theorem native_outlet_power_evaluated (a : TreeR QStar) (k : ℕ) :
    realValue (cl104Pow a (path k)) = realValue a ^ k := by
  induction k with
  | zero =>
    change realValue (cl104Pow a TreeN.zero) = _
    rw [cl104_pow_zero, real_one, pow_zero]
  | succ k ih =>
    change realValue (cl104Pow a (TreeN.succ (path k))) = _
    rw [cl104_pow_succ, real_mul, ih, pow_succ']

theorem native_outlet_emission_weight (p : OmegaNode TreeN.zero) (g : FFLateralSite)
    (b : TreeN) (k : ℕ) :
    realValue (omegaHaarCompletion_energy p (omegaHaarCompletion_scale p
      (cl104Beta b * cl104Pow (cl104A b) (path k)) (ffLateralOut p g TreeN.one))) =
      outletMass (nativeOutletSurvival b) k := by
  have hu := congrArg realValue (cl104_beta_sq b)
  simp only [real_add, real_mul, real_one] at hu
  have hb : realValue (cl104Beta b) * realValue (cl104Beta b) =
      1-realValue (cl104A b)*realValue (cl104A b) := by
    linarith only [hu]
  rw [omegaHaarCompletion_energy_scale,
    ← omegaHaarCompletion_pair_self p (ffLateralOut p g TreeN.one), cl104_gVV, CSR.mul_one]
  simp only [real_mul, native_outlet_power_evaluated, outletMass, nativeOutletSurvival,
    pow_two, mul_pow]
  calc
    _ = (realValue (cl104Beta b) * realValue (cl104Beta b)) *
        (realValue (cl104A b)^k * realValue (cl104A b)^k) := by ring
    _ = _ := by rw [hb]

theorem native_outlet_tail_mass (p : OmegaNode TreeN.zero) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (ho : k.idx ≠ g.out.idx) (hi : k.idx ≠ g.inlet.idx)
    (b : TreeN) (N : ℕ) :
    realValue (omegaHaarCompletion_energy p (cl104Tail p g k b (path N))) =
      ∑ j ∈ Finset.range N, outletMass (nativeOutletSurvival b) j := by
  rw [outlet_mass_prefix, ← omegaHaarCompletion_pair_self, cl104_tail_energy p g k ho hi]
  simp only [real_add, real_neg, real_mul, real_one, native_outlet_power_evaluated,
    nativeOutletSurvival, pow_two, mul_pow, sub_eq_add_neg]

end NativeOutlet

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
#print axioms rotating_complementary_weight
#print axioms register_quadratic_pythagoras
#print axioms finite_weighted_response
#print axioms finite_zero_harmonic_equal_weights
#print axioms outlet_mass_prefix
#print axioms outlet_phase_unit
#print axioms outlet_register_prefix
#print axioms outlet_finite_moment_closed
#print axioms native_outlet_emission_weight
#print axioms native_outlet_tail_mass
#print axioms native_outlet_survival_interval
#print axioms native_outlet_emission_positive
#print axioms native_outlet_smallest_arity
#print axioms outletMoment_from_scaled_coefficients
#print axioms outletComparisonValue

end

end CNNA.PaperFSampling
