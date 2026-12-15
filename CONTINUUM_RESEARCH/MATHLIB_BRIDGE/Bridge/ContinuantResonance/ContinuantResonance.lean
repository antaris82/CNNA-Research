import Phase3_0099.ActionContinuant
import Bridge.RealEvaluation
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
-- CL-65 (claim 78e5f42b51564b8fa9195acaea7ffed0): accepted candidate ContinuantResonance.lean, body verbatim; integrated as comparison module Bridge.ContinuantResonance.ContinuantResonance.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.ContinuantResonance

open LocalStar.Rootless

noncomputable section

def a (s : ℝ) : ℝ := (1-s)/(1+s)

def angle (s : ℝ) : ℝ := Real.arccos (a s)

private theorem a_bounds {s : ℝ} (hs : 0 < s) : -1 < a s ∧ a s < 1 := by
    have hd : 0 < 1+s := by linarith
    unfold a
    constructor
    · exact (lt_div_iff₀ hd).mpr (by linarith)
    · exact (div_lt_iff₀ hd).mpr (by linarith)

theorem angle_cos {s : ℝ} (hs : 0 < s) : Real.cos (angle s) = a s :=
    Real.cos_arccos (a_bounds hs).1.le (a_bounds hs).2.le

theorem angle_sin_pos {s : ℝ} (hs : 0 < s) : 0 < Real.sin (angle s) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr (a_bounds hs).2)
        (Real.arccos_lt_pi.mpr (a_bounds hs).1)

private theorem sin_rec (x t : ℝ) :
    Real.sin (x+t+t) = (Real.cos t + Real.cos t)*Real.sin (x+t) - Real.sin x := by
    have h := Real.sin_sub (x+t) t
    rw [add_sub_cancel_right] at h
    rw [Real.sin_add (x+t) t]
    linarith only [h]

theorem native_continuant_sine (c : QStar) (t : ℝ) (hc : rationalValue c = Real.cos t)
    (n : ℕ) :
    let d := cnnaActionContinuantPair c (path n)
    rationalValue d.1 * Real.sin t = Real.sin ((n:ℝ)*t) ∧
    rationalValue d.2 * Real.sin t = Real.sin (((n:ℝ)+1)*t) := by
    induction n with
    | zero =>
        rw [Nat.cast_zero]
        change rationalValue (CSR.zero : QStar) * Real.sin t = Real.sin ((0:ℝ)*t) ∧
          rationalValue (CSR.one : QStar) * Real.sin t = Real.sin (((0:ℝ)+1)*t)
        rw [rational_zero, rational_one, zero_mul, zero_mul, Real.sin_zero, zero_add, one_mul, one_mul]
        exact ⟨rfl,rfl⟩
    | succ n ih =>
        dsimp only at ih
        let d := cnnaActionContinuantPair c (path n)
        change rationalValue d.2 * Real.sin t = Real.sin (((n+1:ℕ):ℝ)*t) ∧
          rationalValue ((c+c)*d.2 + -d.1) * Real.sin t =
            Real.sin ((((n+1:ℕ):ℝ)+1)*t)
        push_cast
        refine ⟨ih.2, ?_⟩
        rw [rational_add, rational_mul, rational_add, rational_neg, hc]
        calc
          _ = (Real.cos t + Real.cos t) * (rationalValue d.2 * Real.sin t) -
                rationalValue d.1 * Real.sin t := by ring
          _ = _ := by
            rw [ih.1, ih.2]
            rw [show ((n:ℝ)+1)*t = (n:ℝ)*t+t by ring,
                show ((n:ℝ)+1+1)*t = (n:ℝ)*t+t+t by ring]
            exact (sin_rec ((n:ℝ)*t) t).symm

private theorem inv_eval (x : QStar) (hx : rationalValue x ≠ 0) :
    rationalValue (TField.inv x) = (rationalValue x)⁻¹ := by
    have hn : x ≠ CSR.zero := by
      intro h
      exact hx (h ▸ rational_zero)
    have h := congrArg rationalValue (TField.mul_inv_cancel' hn)
    rw [rational_mul, rational_one] at h
    rw [← one_div]
    exact (eq_div_iff hx).mpr ((mul_comm _ _).trans h)

def sQ (k l : ℚ) : ℚ := k*k*l

private theorem native_den_eval (k l : ℚ) :
    rationalValue (CSR.one + rationalInput k*rationalInput k*rationalInput l) = 1 + (sQ k l : ℝ) := by
    rw [rational_add, rational_one, rational_mul, rational_mul, rationalInput_spec,
      rationalInput_spec, sQ]
    push_cast
    rfl

private theorem den_ne (k l : ℚ) (hs : 0 < (sQ k l : ℝ)) :
    (CSR.one + rationalInput k*rationalInput k*rationalInput l : QStar) ≠ CSR.zero := by
    intro q
    have h := native_den_eval k l
    rw [q, rational_zero] at h
    linarith

theorem eval_coeffs (k l : ℚ) (hs : 0 < (sQ k l : ℝ)) :
    rationalValue (cnnaWaveA (rationalInput k) (rationalInput l)) = a (sQ k l) ∧
    rationalValue (cnnaWaveB (rationalInput k) (rationalInput l)) =
        (2*(k:ℝ))/(1+(sQ k l : ℝ)) := by
    have hd : rationalValue (CSR.one + rationalInput k*rationalInput k*rationalInput l) ≠ 0 := by
      rw [native_den_eval]
      linarith
    constructor
    · unfold cnnaWaveA a
      rw [rational_mul, inv_eval _ hd, native_den_eval,
        rational_add, rational_one, rational_neg, rational_mul, rational_mul,
        rationalInput_spec, rationalInput_spec, div_eq_mul_inv]
      congr 1
      unfold sQ
      push_cast
      ring
    · unfold cnnaWaveB
      rw [rational_mul, inv_eval _ hd, native_den_eval,
        rational_add, rationalInput_spec, two_mul, div_eq_mul_inv]

def coeff (k l : ℚ) (n : ℕ) : ℝ :=
    rationalValue ((p3ctWaveIterate (rationalInput k) (rationalInput l)
        (TreeN.succ (path n)) (CSR.zero,CSR.one)).1)

theorem coeff_eq (k l : ℚ) (hs : 0 < (sQ k l : ℝ)) (n : ℕ) :
    coeff k l n =
      rationalValue (cnnaWaveB (rationalInput k) (rationalInput l)) *
      rationalValue (cnnaActionContinuantPair
        (cnnaWaveA (rationalInput k) (rationalInput l)) (path n)).2 := by
    unfold coeff
    rw [(cnnaMode_endpoint_coefficient _ _ CSR.one (path n) (den_ne k l hs)).2,
        rational_mul, rational_mul, rational_one, mul_one]

private theorem s_pos (k l : ℚ) (hk : k ≠ 0) (hl : 0 < l) : 0 < (sQ k l : ℝ) := by
    exact_mod_cast (mul_pos (mul_self_pos.mpr hk) hl : 0 < sQ k l)

theorem normalized (k l : ℚ) (hk : k ≠ 0) (hl : 0 < l) (n : ℕ) :
    Real.sqrt (l:ℝ) * |coeff k l n| = |Real.sin (((n:ℝ)+1)*angle (sQ k l))| := by
    have hs := s_pos k l hk hl
    have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
    let A := cnnaWaveA (rationalInput k) (rationalInput l)
    let B := cnnaWaveB (rationalInput k) (rationalInput l)
    have hc : rationalValue A = Real.cos (angle (sQ k l)) :=
      (eval_coeffs k l hs).1.trans (angle_cos hs).symm
    have hu := congrArg rationalValue
      (cnnaWaveCayley_unit (rationalInput k) (rationalInput l) (den_ne k l hs))
    change rationalValue (A*A + rationalInput l*(B*B)) = rationalValue CSR.one at hu
    rw [rational_add, rational_mul A, rational_mul (rationalInput l), rational_mul B,
      rationalInput_spec, rational_one, hc] at hu
    have hsin := angle_sin_pos hs
    have hb : Real.sqrt (l:ℝ) * |rationalValue B| = Real.sin (angle (sQ k l)) := by
      have hh : (Real.sqrt (l:ℝ) * |rationalValue B|)^2 =
          (Real.sin (angle (sQ k l)))^2 := by
        rw [mul_pow, Real.sq_sqrt hlr.le, sq_abs]
        nlinarith only [hu, Real.sin_sq_add_cos_sq (angle (sQ k l))]
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hh with h | h
      · exact h
      · have hz := mul_nonneg (Real.sqrt_nonneg (l:ℝ)) (abs_nonneg (rationalValue B))
        linarith
    have hd := (native_continuant_sine A (angle (sQ k l)) hc n).2
    rw [coeff_eq k l hs, abs_mul, ← mul_assoc, hb, ← hd, abs_mul, abs_of_pos hsin, mul_comm]

private theorem cos_rational (s : ℚ) : ∃ q : ℚ, a (s:ℝ) = (q:ℝ) := by
    refine ⟨(1-s)/(1+s),?_⟩
    unfold a
    push_cast
    rfl

theorem resonance_angle {s : ℚ} (hs : 0 < (s:ℝ)) :
    (∃ n : ℕ, Real.sin (((n:ℝ)+1)*angle (s:ℝ)) = 0) ↔
      (s = 3 ∨ s = 1 ∨ s = 1/3) := by
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hn
      have hN : (n:ℝ)+1 ≠ 0 := by positivity
      have hrat : ∃ q : ℚ, angle (s:ℝ) = (q:ℝ)*Real.pi := by
        refine ⟨(j:ℚ)/((n:ℚ)+1),?_⟩
        push_cast
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff hN).mpr
        exact (mul_comm _ _).trans hj.symm
      have hq : ∃ q : ℚ, Real.cos (angle (s:ℝ)) = (q:ℝ) := by
        rw [angle_cos hs]
        exact cos_rational s
      have h := niven hrat hq
      rw [angle_cos hs] at h
      have hab := a_bounds hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      have hd : 0 < 1+(s:ℝ) := by linarith
      rcases h with h | h | h | h | h
      · linarith [hab.1]
      · left
        unfold a at h
        have h' := (div_eq_iff hd.ne').mp h
        exact_mod_cast (show (s:ℝ) = 3 by linarith)
      · right; left
        unfold a at h
        have h' := (div_eq_iff hd.ne').mp h
        exact_mod_cast (show (s:ℝ) = 1 by linarith)
      · right; right
        unfold a at h
        have h' := (div_eq_iff hd.ne').mp h
        apply Rat.cast_injective (α := ℝ)
        push_cast
        linarith
      · linarith [hab.2]
    · rintro (rfl | rfl | rfl)
      · refine ⟨2,?_⟩
        have h : angle (3:ℝ) = Real.pi * (2/3) := by
          unfold angle
          have ha : Real.cos (Real.pi*(2/3)) = a 3 := by
            rw [show Real.pi*(2/3) = Real.pi-Real.pi/3 by ring,
                Real.cos_pi_sub, Real.cos_pi_div_three]
            norm_num [a]
          rw [← ha, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
        norm_num only [Rat.cast_ofNat, Nat.cast_ofNat]
        rw [h, show (3:ℝ)*(Real.pi*(2/3)) = (2:ℕ)*Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi 2
      · refine ⟨1,?_⟩
        have h : angle (1:ℝ) = Real.pi/2 := by
          unfold angle
          rw [show a (1:ℝ) = 0 by norm_num [a], Real.arccos_zero]
        norm_num only [Rat.cast_one, Nat.cast_one]
        rw [h, show (2:ℝ)*(Real.pi/2) = Real.pi by ring, Real.sin_pi]
      · refine ⟨2,?_⟩
        have h : angle (1/3:ℝ) = Real.pi/3 := by
          unfold angle
          rw [show a (1/3:ℝ) = Real.cos (Real.pi/3) by rw [Real.cos_pi_div_three]; norm_num [a],
            Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
        push_cast
        rw [h, show ((2:ℝ)+1)*(Real.pi/3) = Real.pi by ring, Real.sin_pi]

theorem exact_resonance (k l : ℚ) (hk : k ≠ 0) (hl : 0 < l) :
    (∃ n : ℕ, coeff k l n = 0) ↔ (sQ k l = 3 ∨ sQ k l = 1 ∨ sQ k l = 1/3) := by
    have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
    rw [← resonance_angle (s_pos k l hk hl)]
    apply exists_congr
    intro n
    calc
      coeff k l n = 0 ↔ Real.sqrt (l:ℝ) * |coeff k l n| = 0 := by
        rw [mul_eq_zero, or_iff_right (Real.sqrt_pos.2 hlr).ne', abs_eq_zero]
      _ ↔ _ := by rw [normalized k l hk hl, abs_eq_zero]

theorem finite_horizon (k l : ℚ) (hk : k ≠ 0) (hl : 0 < l) {H : ℕ} (hH : 0 < H) :
    ∃ n : ℕ, n < H ∧ Real.sqrt (l:ℝ) * |coeff k l n| ≤ Real.pi / ((H:ℝ)+1) := by
    let t := angle (sQ k l)
    obtain ⟨r,hr,hrH,he⟩ := Real.exists_nat_abs_mul_sub_round_le (t/Real.pi) hH
    let j : ℤ := round ((r:ℝ)*(t/Real.pi))
    have h0 := Real.abs_sin_sub_sin_le ((r:ℝ)*t) ((j:ℝ)*Real.pi)
    rw [Real.sin_int_mul_pi, sub_zero] at h0
    have hh := mul_le_mul_of_nonneg_right he Real.pi_pos.le
    change |(r:ℝ)*(t/Real.pi)-(j:ℝ)| * Real.pi ≤ _ at hh
    have hab : |(r:ℝ)*t - (j:ℝ)*Real.pi| =
        |(r:ℝ)*(t/Real.pi)-(j:ℝ)| * Real.pi := by
      calc
        _ = |((r:ℝ)*(t/Real.pi)-(j:ℝ))*Real.pi| := by
          rw [sub_mul, mul_assoc (r:ℝ), div_mul_cancel₀ _ Real.pi_ne_zero]
        _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]
    have hπ : 1 / ((H:ℝ)+1) * Real.pi = Real.pi / ((H:ℝ)+1) := by ring
    rw [← hab, hπ] at hh
    have hb := h0.trans hh
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    refine ⟨n, by omega, ?_⟩
    rw [normalized k l hk hl]
    simpa only [Nat.cast_succ] using hb

private theorem evaluated_affine_pair (k l x p : QStar) (n : TreeN) :
    let z := p3ctWaveIterate k l n (x,p)
    let u := p3ctWaveIterate k l n (x,CSR.zero)
    let v := p3ctWaveIterate k l n (CSR.zero,CSR.one)
    rationalValue z.1 = rationalValue u.1 + rationalValue v.1 * rationalValue p ∧
    rationalValue z.2 = rationalValue u.2 + rationalValue v.2 * rationalValue p := by
    induction n with
    | nil =>
        dsimp only [p3ctWaveIterate]
        rw [rational_zero, rational_one, zero_mul, one_mul, add_zero, zero_add]
        exact ⟨rfl,rfl⟩
    | cons c n ih =>
        dsimp only at ih
        simp only [p3ctWaveIterate, cnnaWaveMode, rational_add, rational_mul, rational_neg]
        rw [ih.1, ih.2]
        constructor <;> ring

def endpoint (k l : ℚ) (x p : QStar) (n : ℕ) : ℝ :=
    rationalValue ((p3ctWaveIterate (rationalInput k) (rationalInput l)
        (TreeN.succ (path n)) (x,p)).1)

theorem endpoint_affine (k l : ℚ) (x p : QStar) (n : ℕ) :
    endpoint k l x p n = endpoint k l x CSR.zero n + coeff k l n * rationalValue p :=
    (evaluated_affine_pair _ _ x p (TreeN.succ (path n))).1

theorem nonresonant_unique (k l : ℚ) (hk : k ≠ 0) (hl : 0 < l)
    (hs : ¬ (sQ k l = 3 ∨ sQ k l = 1 ∨ sQ k l = 1/3)) (x : QStar) (n : ℕ) :
    Function.Injective (fun p => endpoint k l x p n) := by
    intro p q hh
    change endpoint k l x p n = endpoint k l x q n at hh
    rw [endpoint_affine k l x p n, endpoint_affine k l x q n] at hh
    have hc : coeff k l n ≠ 0 := fun h => hs ((exact_resonance k l hk hl).mp ⟨n,h⟩)
    apply rational_injective
    exact mul_left_cancel₀ hc (add_left_cancel hh)

theorem arbitrarily_small (k l : ℚ) (hk : k ≠ 0) (hl : 0 < l) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, |coeff k l n| < ε := by
    have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
    have hs := Real.sqrt_pos.2 hlr
    have hd := mul_pos hs he
    obtain ⟨H,hH⟩ := exists_nat_gt (Real.pi / (Real.sqrt (l:ℝ) * ε))
    have hHp : 0 < H := by
      exact Nat.cast_pos.mp ((div_pos Real.pi_pos hd).trans hH)
    obtain ⟨n,_,hn⟩ := finite_horizon k l hk hl hHp
    refine ⟨n,?_⟩
    have hden : 0 < (H:ℝ)+1 := by positivity
    have hlim : Real.pi / ((H:ℝ)+1) < Real.sqrt (l:ℝ) * ε := by
      apply (div_lt_iff₀ hden).mpr
      have h : Real.pi / (Real.sqrt (l:ℝ) * ε) < (H:ℝ)+1 := by linarith
      exact ((div_lt_iff₀ hd).mp h).trans_eq (mul_comm _ _)
    exact (mul_lt_mul_iff_of_pos_left hs).mp (hn.trans_lt hlim)

theorem no_uniform_inverse_bound (k l : ℚ) (hk : k ≠ 0) (hl : 0 < l)
    (x : QStar) {C : ℝ} (hC : 0 < C) :
    ∃ n : ℕ, 1 > C * |endpoint k l x CSR.one n - endpoint k l x CSR.zero n| := by
    obtain ⟨n, hn⟩ := arbitrarily_small k l hk hl (one_div_pos.mpr hC)
    refine ⟨n, ?_⟩
    rw [endpoint_affine k l x CSR.one n, rational_one, mul_one, add_sub_cancel_left]
    exact (mul_lt_mul_of_pos_left hn hC).trans_eq (by field_simp)

#print axioms angle_cos
#print axioms angle_sin_pos
#print axioms no_uniform_inverse_bound
#print axioms native_continuant_sine
#print axioms coeff_eq
#print axioms normalized
#print axioms resonance_angle
#print axioms exact_resonance
#print axioms finite_horizon
#print axioms endpoint_affine
#print axioms nonresonant_unique
#print axioms arbitrarily_small

end
end CNNAComparison.ContinuantResonance
