import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic
-- CL-37 (claim 5d823bc9f35d4b77b282f6793216e9d1): accepted candidate RectangleAngle.lean, body verbatim; integrated as comparison module Bridge.RectangleRotation.RectangleAngle.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.CL37
open Set
noncomputable section

def corner (a t : ℝ) : ℝ := Real.arccos (Real.sqrt (a*t))

def turn (a z m n : ℝ) : ℝ :=
    corner z m - corner a m - (corner z n - corner a n)

private def ratio (a t : ℝ) : ℝ := Real.sqrt a / Real.sqrt (1-a*t)

private theorem hasDerivAt_corner (a t : ℝ)
    (ha : a ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (corner a) (-ratio a t / (2 * Real.sqrt t)) t := by
    have hp : 0 < a*t := mul_pos ha.1 ht.1
    have hu : a*t < 1 := by nlinarith [mul_pos ha.1 (sub_pos.mpr ht.2), ha.2]
    have hs : Real.sqrt (a*t) < 1 := by
        have hsq := Real.sq_sqrt hp.le
        nlinarith [Real.sqrt_nonneg (a*t)]
    have he : Real.sqrt (a*t) ≠ -1 := by linarith [Real.sqrt_nonneg (a*t)]
    have h := (Real.hasDerivAt_arccos he hs.ne).comp t
        ((Real.hasDerivAt_sqrt hp.ne').comp t ((hasDerivAt_id t).const_mul a))
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha.1
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
    have hsr : 0 < Real.sqrt (1-a*t) := Real.sqrt_pos.2 (sub_pos.2 hu)
    rw [Real.sq_sqrt hp.le, Real.sqrt_mul ha.1.le] at h
    convert h using 1
    · rfl
    · dsimp [ratio]
      field_simp
      nlinarith [Real.sq_sqrt ha.1.le]

private theorem hasDerivAt_ratio (a t : ℝ)
    (ha : a ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => ratio x t) (1/(2*Real.sqrt a * (Real.sqrt (1-a*t))^3)) a := by
    have hu : a*t < 1 := by nlinarith [mul_pos ha.1 (sub_pos.mpr ht.2), ha.2]
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha.1
    have hsr : 0 < Real.sqrt (1-a*t) := Real.sqrt_pos.2 (sub_pos.2 hu)
    have hlin := (hasDerivAt_const a (1:ℝ)).sub ((hasDerivAt_id a).mul_const t)
    have ht' := (Real.hasDerivAt_sqrt (sub_pos.2 hu).ne').comp a hlin
    have h := (Real.hasDerivAt_sqrt ha.1.ne').div ht' hsr.ne'
    convert h using 1
    · rfl
    · change 1/(2*Real.sqrt a * (Real.sqrt (1-a*t))^3) =
          ((1/(2*Real.sqrt a))*Real.sqrt (1-a*t) -
           Real.sqrt a * (1/(2*Real.sqrt (1-a*t))*(0-1*t))) /
             (Real.sqrt (1-a*t))^2
      field_simp [hsa.ne',hsr.ne']
      ring_nf
      rw [Real.sq_sqrt ha.1.le,Real.sq_sqrt (sub_pos.2 hu).le]; ring

private theorem ratio_slope (a z t : ℝ) (ha : 0 < a) (haz : a < z)
    (hz : z < 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (z-a)/2 ≤ ratio z t - ratio a t := by
    have h0 (x : ℝ) (hx : x ∈ Icc a z) : x ∈ Ioo (0:ℝ) 1 :=
        ⟨ha.trans_le hx.1,hx.2.trans_lt hz⟩
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun x => ratio x t)
        (fun x => 1/(2*Real.sqrt x * (Real.sqrt (1-x*t))^3)) haz
        (fun x hx => (hasDerivAt_ratio x t (h0 x hx) ht).continuousAt.continuousWithinAt)
        (fun x hx => (hasDerivAt_ratio x t (h0 x ⟨hx.1.le,hx.2.le⟩) ht))
    have hxx := h0 x ⟨hx.1.le,hx.2.le⟩
    have hxt : x*t < 1 := by nlinarith [mul_pos hxx.1 (sub_pos.mpr ht.2),hxx.2]
    have hs : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hxx.2.le
    have hq : Real.sqrt (1-x*t) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [mul_pos hxx.1 ht.1])
    have hq0 := Real.sqrt_nonneg (1-x*t)
    have hq3 : (Real.sqrt (1-x*t))^3 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hq0 hq 3
    have hd : 0 < 2*Real.sqrt x * (Real.sqrt (1-x*t))^3 := mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hxx.1)) (pow_pos (Real.sqrt_pos.2 (sub_pos.2 hxt)) 3)
    have hden : 2*Real.sqrt x * (Real.sqrt (1-x*t))^3 ≤ 2 := by
        calc
            _ ≤ 2 * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hq3
                    (pow_nonneg hq0 3) (by norm_num)
            _ = 2 := by norm_num
    have hh : (1:ℝ)/2 ≤ 1/(2*Real.sqrt x * (Real.sqrt (1-x*t))^3) := by
        apply (le_div_iff₀ hd).2
        linarith
    rw [he] at hh
    have hmul := (le_div_iff₀ (sub_pos.2 haz)).1 hh
    linarith

theorem turn_lower (a z m n : ℝ) (ha : 0 < a) (haz : a < z) (hz : z < 1)
    (hm : 0 < m) (hmn : m < n) (hn : n < 1) :
    (z-a)*(n-m)/4 ≤ turn a z m n := by
    have h0 (t : ℝ) (ht : t ∈ Icc m n) : t ∈ Ioo (0:ℝ) 1 :=
        ⟨hm.trans_le ht.1,ht.2.trans_lt hn⟩
    have hA : a ∈ Ioo (0:ℝ) 1 := ⟨ha,haz.trans hz⟩
    have hZ : z ∈ Ioo (0:ℝ) 1 := ⟨ha.trans haz,hz⟩
    have hD (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
        HasDerivAt (fun t => corner a t - corner z t)
            ((ratio z t - ratio a t)/(2*Real.sqrt t)) t := by
        convert (hasDerivAt_corner a t hA ht).sub (hasDerivAt_corner z t hZ ht) using 1
        ring
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun t => corner a t - corner z t)
        (fun t => (ratio z t - ratio a t)/(2*Real.sqrt t)) hmn
        (fun t ht => (hD t (h0 t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hD t (h0 t ⟨ht.1.le,ht.2.le⟩)))
    have hT := h0 t ⟨ht.1.le,ht.2.le⟩
    have hd : 0 < 2 * Real.sqrt t := mul_pos (by norm_num) (Real.sqrt_pos.2 hT.1)
    have hS : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr hT.2.le
    have hR : (z-a)/4 ≤ (ratio z t - ratio a t)/(2*Real.sqrt t) := by
        apply (le_div_iff₀ hd).2
        have h := ratio_slope a z t ha haz hz hT
        nlinarith [mul_nonneg (sub_nonneg.2 hS) (sub_nonneg.2 haz.le)]
    rw [he] at hR
    have hmul := (le_div_iff₀ (sub_pos.2 hmn)).1 hR
    unfold turn
    linarith

theorem turn_positive (a z m n : ℝ) (ha : 0 < a) (haz : a < z) (hz : z < 1)
    (hm : 0 < m) (hmn : m < n) (hn : n < 1) : 0 < turn a z m n :=
    (by positivity : 0 < (z-a)*(n-m)/4).trans_le (turn_lower a z m n ha haz hz hm hmn hn)

theorem rectangle_phase (a z m n : ℝ) (L R R' L' : Circle)
    (hl : L * Circle.exp (corner a m) = Circle.exp (corner z m))
    (hr : R = 1) (hr' : R' = 1)
    (hl' : L' * Circle.exp (corner a n) = Circle.exp (corner z n)) :
    (R' * L) / (L' * R) = Circle.exp (turn a z m n) := by
    have hl0 : L = Circle.exp (corner z m - corner a m) :=
        (eq_div_iff_mul_eq'.2 hl).trans (Circle.exp_sub _ _).symm
    have hl1 : L' = Circle.exp (corner z n - corner a n) :=
        (eq_div_iff_mul_eq'.2 hl').trans (Circle.exp_sub _ _).symm
    rw [hr,hr',one_mul,mul_one,hl0,hl1,← Circle.exp_sub]
    rfl

theorem circle_closure_of_small_turns (G : Subgroup Circle)
    (hsmall : ∀ ε > (0:ℝ), ∃ t, 0 < t ∧ t < ε ∧ Circle.exp t ∈ G) :
    closure (G : Set Circle) = univ := by
    apply eq_univ_of_forall
    intro w
    have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
    obtain ⟨x,hx⟩ := (Complex.norm_eq_one_iff _).1 hw
    have hw' : Circle.exp x = w := Subtype.ext hx
    apply Metric.mem_closure_iff.2
    intro ε hε
    have hc := (Metric.continuousAt_iff.mp
        (Circle.exp.continuous.continuousAt (x := x)) ε hε)
    obtain ⟨δ,hδ,hd⟩ := hc
    obtain ⟨t,ht,htδ,hG⟩ := hsmall δ hδ
    let j : ℤ := ⌊x/t⌋
    have hj0 : (j:ℝ)*t ≤ x := (le_div_iff₀ ht).1 (Int.floor_le _)
    have hj1 : x < ((j:ℝ)+1)*t := (div_lt_iff₀ ht).1 (Int.lt_floor_add_one _)
    have hj : dist ((j:ℝ)*t) x < δ := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hj0)]
        linarith
    refine ⟨Circle.exp ((j:ℝ)*t), ?_, ?_⟩
    · rw [Circle.exp_intCast_mul]
      exact G.zpow_mem hG j
    · rw [← hw',dist_comm]
      exact hd hj

end
end CNNAComparison.CL37

#print axioms CNNAComparison.CL37.turn_lower
#print axioms CNNAComparison.CL37.turn_positive

#print axioms CNNAComparison.CL37.rectangle_phase
#print axioms CNNAComparison.CL37.circle_closure_of_small_turns
