import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
-- CL-57 (claim 4ed688b3197043bf9351a9c862617eab): accepted candidate file candidates/CL-57/7b53f9b9ff594f3290d4c84960377933/CL57Scalar.lean, body verbatim; integrated as comparison module Bridge.JointTorus.CL57Scalar.
-- No import line was renamed; all other lines are unchanged.

noncomputable section

namespace CL57

def lam (s : Bool) : ℝ := if s then 1/9 else 1/27
def cv (s : Bool) : ℝ := 1 - 2*lam s
def gval (s : Bool) : ℝ := lam s - lam s * lam s
def sn (s : Bool) : ℝ := 2 * Real.sqrt (gval s)
def multiplier (s : Bool) : ℂ := ⟨cv s, sn s⟩

theorem gval_pos (s : Bool) : 0 < gval s := by
  cases s <;> norm_num [gval,lam]

theorem multiplier_normSq (s : Bool) : Complex.normSq (multiplier s) = 1 := by
  have h := Real.sq_sqrt (le_of_lt (gval_pos s))
  change cv s * cv s + sn s * sn s = 1
  unfold sn cv gval
  unfold gval at h
  nlinarith

theorem multiplier_norm (s : Bool) : ‖multiplier s‖ = 1 := by
  have hh := Complex.sq_norm (multiplier s)
  rw [multiplier_normSq] at hh
  have hn := norm_nonneg (multiplier s)
  have he : ‖multiplier s‖^2 = (1:ℝ)^2 := by rw [hh,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact he
  · linarith

theorem multiplier_re_false : (multiplier false).re = 25/27 := by
  norm_num [multiplier,cv,lam]

theorem multiplier_re_true : (multiplier true).re = 7/9 := by
  norm_num [multiplier,cv,lam]

private theorem sqrt_d27 : Real.sqrt (gval false) = Real.sqrt 26 / 27 := by
  have h1 := Real.sq_sqrt (le_of_lt (gval_pos false))
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 26 by norm_num)
  have he : (Real.sqrt (gval false))^2 = (Real.sqrt 26 / 27)^2 := by
    rw [h1]
    norm_num [gval,lam]
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hi|hi
  · exact hi
  · have hpos := Real.sqrt_pos.2 (show (0:ℝ) < 26 by norm_num)
    have hnon := Real.sqrt_nonneg (gval false)
    linarith

private theorem sqrt_d9 : Real.sqrt (gval true) = 2 * Real.sqrt 2 / 9 := by
  have h1 := Real.sq_sqrt (le_of_lt (gval_pos true))
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have he : (Real.sqrt (gval true))^2 = (2 * Real.sqrt 2 / 9)^2 := by
    rw [h1]
    norm_num [gval,lam]
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hi|hi
  · exact hi
  · have hpos := Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)
    have hnon := Real.sqrt_nonneg (gval true)
    linarith

theorem multiplier_exact_false :
    multiplier false = ⟨25/27, 2 * Real.sqrt 26 / 27⟩ := by
  apply Complex.ext
  · exact multiplier_re_false
  · change sn false = _
    rw [sn,sqrt_d27]
    ring

theorem multiplier_exact_true :
    multiplier true = ⟨7/9, 4 * Real.sqrt 2 / 9⟩ := by
  apply Complex.ext
  · exact multiplier_re_true
  · change sn true = _
    rw [sn,sqrt_d9]
    ring

def coord (s : Bool) (x y : ℝ) : ℂ := ⟨x, Real.sqrt (gval s)*y⟩

theorem coord_step (s : Bool) (x y : ℝ) :
    coord s (cv s*x - 2*gval s*y) (2*x+cv s*y) =
      multiplier s * coord s x y := by
  have h := Real.mul_self_sqrt (le_of_lt (gval_pos s))
  apply Complex.ext
  · change cv s*x-2*gval s*y = cv s*x-(2*Real.sqrt (gval s))*(Real.sqrt (gval s)*y)
    rw [show (2*Real.sqrt (gval s))*(Real.sqrt (gval s)*y) =
        2*(Real.sqrt (gval s)*Real.sqrt (gval s))*y by ring,h]
  · change Real.sqrt (gval s)*(2*x+cv s*y) =
      cv s*(Real.sqrt (gval s)*y)+(2*Real.sqrt (gval s))*x
    ring

open scoped BigOperators

theorem finite_fourier_bound (z : ℂ) (hz : z ≠ 1) (hu : ‖z‖ = 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, z^k‖ ≤ 2 / ‖z-1‖ := by
  rw [geom_sum_eq hz,norm_div]
  have h := norm_sub_le (z^n) 1
  rw [norm_pow,hu,one_pow,norm_one,one_add_one_eq_two] at h
  exact div_le_div_of_nonneg_right h (norm_nonneg _)

theorem character_no_decay (z : ℂ) (hu : ‖z‖ = 1) (n : ℕ) : ‖z^n‖ = 1 := by
  rw [norm_pow,hu,one_pow]

def traceQ (s : Bool) : ℚ := if s then 14/9 else 50/27

private theorem trace_between (s : Bool) : 1 < traceQ s ∧ traceQ s < 2 := by
  cases s <;> norm_num [traceQ]

theorem exact_trace (s : Bool) :
    multiplier s + star (multiplier s) = (traceQ s : ℂ) := by
  cases s
  · rw [multiplier_exact_false]
    apply Complex.ext <;> norm_num [traceQ,Complex.add_re,Complex.add_im,Complex.star_def]
  · rw [multiplier_exact_true]
    apply Complex.ext <;> norm_num [traceQ,Complex.add_re,Complex.add_im,Complex.star_def]

theorem no_positive_root (s : Bool) (n : ℕ) (hn : 0 < n) :
    multiplier s ^ n ≠ 1 := by
  intro h
  have ha : IsIntegral ℤ (multiplier s) :=
    IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)
  have hc : star (multiplier s) ^ n = 1 := by
    have hh := congrArg (starRingEnd ℂ) h
    change (starRingEnd ℂ (multiplier s)) ^ n = 1
    simpa only [map_pow,map_one] using hh
  have hb : IsIntegral ℤ (star (multiplier s)) :=
    IsIntegral.of_pow hn (by rw [hc]; exact isIntegral_one)
  have ht := ha.add hb
  rw [exact_trace,isIntegral_ratCast_iff] at ht
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
  change (k : ℚ) = traceQ s at hk
  have h1 : (1:ℤ) < k := by exact_mod_cast (hk.symm ▸ (trace_between s).1)
  have h2 : k < (2:ℤ) := by exact_mod_cast (hk.symm ▸ (trace_between s).2)
  omega

theorem separate_character {G : Type*} [CommGroup G] (u v : G)
    (hu : ∀ m : ℤ, u^m = 1 → m = 0) (hv : ∀ n : ℤ, v^n = 1 → n = 0)
    (m n : ℤ) (h : u^m * v^n = 1) (hflip : u^(-m) * v^n = 1) :
    m = 0 ∧ n = 0 := by
  have he : u^(m+m) = 1 := by
    calc
      _ = (u^m * v^n) * (u^(-m) * v^n)⁻¹ := by
        rw [zpow_add,zpow_neg]
        group
      _ = _ := by rw [h,hflip,inv_one,mul_one]
  have hm : m = 0 := by have hm2 := hu _ he; omega
  have hnv : v^n = 1 := by rw [hm,zpow_zero,one_mul] at h; exact h
  exact ⟨hm,hv n hnv⟩

theorem mixed_fixed_zero (x y z w : ℝ)
    (h00 : (25/27)*(7/9)*x + (25/27)*2*y + 2*(7/9)*z + 4*w = x)
    (h01 : (25/27)*(-(16/81))*x + (25/27)*(7/9)*y + 2*(-(16/81))*z + 2*(7/9)*w = y)
    (h10 : (-(52/729))*(7/9)*x + (-(52/729))*2*y + (25/27)*(7/9)*z + (25/27)*2*w = z)
    (h11 : (-(52/729))*(-(16/81))*x + (-(52/729))*(7/9)*y +
        (25/27)*(-(16/81))*z + (25/27)*(7/9)*w = w) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end CL57
