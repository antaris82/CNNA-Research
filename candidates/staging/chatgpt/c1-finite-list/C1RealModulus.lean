import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CNNAComparison.RealModulus

noncomputable section

open scoped InnerProductSpace
open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "A" => V →L[ℝ] V

private def bound : ℕ → ℝ
    | 0 => 0
    | n + 1 => (1 + bound n * bound n) / 2

private def step (B : A) : ℕ → A
    | 0 => 0
    | n + 1 => (1 / 2 : ℝ) • (B + step B n * step B n)

private theorem bound_mono : Monotone bound := by
    apply monotone_nat_of_le_succ
    intro n
    rw [bound]
    nlinarith [sq_nonneg (bound n - 1)]

private theorem bound_le (n : ℕ) : bound n ≤ 1 := by
    induction n with
    | zero => rw [bound]; exact zero_le_one
    | succ n ih =>
        have hz : 0 ≤ bound n := bound_mono (Nat.zero_le n)
        rw [bound]
        nlinarith

private theorem step_le {B : A} (hB : ‖B‖ ≤ 1) (n : ℕ) : ‖step B n‖ ≤ bound n := by
    induction n with
    | zero => rw [step, bound, norm_zero]
    | succ n ih =>
        rw [step, bound, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hsq := (norm_mul_le (step B n) (step B n)).trans
            (mul_self_le_mul_self (norm_nonneg _) ih)
        linarith [norm_add_le B (step B n * step B n)]

private theorem step_dist {B : A} (hB : ‖B‖ ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    ‖step B n - step B m‖ ≤ bound n - bound m := by
    induction m generalizing n with
    | zero =>
        rw [step, bound, sub_zero, sub_zero]
        exact step_le hB n
    | succ m ih =>
        cases n with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hmn)
        | succ n =>
            have hd := ih (Nat.le_of_succ_le_succ hmn)
            let X := step B n
            let Y := step B m
            have he : X * X - Y * Y = X * (X - Y) + (X - Y) * Y := by
                rw [mul_sub, sub_mul, sub_add_sub_cancel]
            have h1 := (norm_mul_le X (X - Y)).trans
                (mul_le_mul (step_le hB n) hd (norm_nonneg _) ((norm_nonneg X).trans (step_le hB n)))
            have h2 := (norm_mul_le (X - Y) Y).trans
                (mul_le_mul hd (step_le hB m) (norm_nonneg _) ((norm_nonneg (X - Y)).trans hd))
            have h3 := norm_add_le (X * (X - Y)) ((X - Y) * Y)
            rw [step.eq_2 B n, step.eq_2 B m, ← smul_sub, add_sub_add_left_eq_sub, norm_smul,
                Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                he, bound.eq_2 n, bound.eq_2 m]
            linarith

private theorem step_cauchy {B : A} (hB : ‖B‖ ≤ 1) : CauchySeq (step B) := by
    have hu : BddAbove (Set.range bound) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact bound_le n
    have hc := (tendsto_atTop_ciSup bound_mono hu).cauchySeq
    have hd (m n : ℕ) (h : m ≤ n) :
            dist (step B n) (step B m) ≤ dist (bound n) (bound m) := by
        rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (bound_mono h))]
        exact step_dist hB h
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    rcases le_total m n with h | h
    · exact (hd m n h).trans_lt (hN n hn m hm)
    · rw [dist_comm]
      exact (hd n m h).trans_lt (hN m hm n hn)

variable [CompleteSpace V]

private theorem fixed {B K : A} (hB : ‖B‖ ≤ 1) (hb : star B = B) (hbk : Commute B K) :
    ∃ R : A, ‖R‖ ≤ 1 ∧ star R = R ∧ Commute R K ∧
        R + R = B + R * R := by
    obtain ⟨R, hr⟩ := cauchySeq_tendsto_of_complete (step_cauchy hB)
    have hs (n : ℕ) : star (step B n) = step B n ∧ Commute (step B n) K := by
        induction n with
        | zero => rw [step]; exact ⟨star_zero _, Commute.zero_left _⟩
        | succ n ih =>
            rw [step]
            refine ⟨?_, (hbk.add_left (ih.2.mul_left ih.2)).smul_left _⟩
            rw [star_smul, star_trivial, star_add, star_mul, ih.1, hb]
    have he : R = (1 / 2 : ℝ) • (B + R * R) := by
        apply tendsto_nhds_unique_of_eventuallyEq (hr.comp (tendsto_add_atTop_nat 1))
            ((tendsto_const_nhds.add (hr.mul hr)).const_smul _)
        exact Eventually.of_forall (fun n => step.eq_2 B n)
    refine ⟨R, le_of_tendsto hr.norm (Eventually.of_forall (fun n => (step_le hB n).trans (bound_le n))),
        tendsto_nhds_unique_of_eventuallyEq hr.star hr (Eventually.of_forall (fun n => (hs n).1)),
        tendsto_nhds_unique_of_eventuallyEq (hr.mul_const K) (hr.const_mul K)
            (Eventually.of_forall (fun n => (hs n).2.eq)), ?_⟩
    calc
        R + R = (2 : ℝ) • R := (two_smul ℝ R).symm
        _ = _ := by
            conv_lhs => rw [he, smul_smul]
            rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]

private theorem residual_bound (K : A) (hk : star K = -K) (hb : ‖K‖ ≤ 2) :
    ‖(1 : A) + (1 / 4 : ℝ) • (K * K)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    have he : ⟪x, K (K x)⟫_ℝ = - ‖K x‖ ^ 2 := by
        have h := K.adjoint_inner_left (K x) x
        rw [← ContinuousLinearMap.star_eq_adjoint, hk, neg_apply,
            inner_neg_left, real_inner_self_eq_norm_sq] at h
        linarith
    have hd := (K.le_opNorm (K x)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [one_mul, add_apply, one_apply_eq_self,
        smul_apply, mul_apply_eq_comp]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, real_inner_smul_right, he, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [sq_nonneg ‖K x‖]

theorem modulus (K : A) (hk : star K = -K) (hb : ‖K‖ ≤ 2) :
    ∃ H : A, star H = H ∧ (∀ x, 0 ≤ ⟪x, H x⟫_ℝ) ∧ Commute H K ∧ H * H = -(K * K) := by
    let B : A := 1 + (1 / 4 : ℝ) • (K * K)
    have hb' : star B = B := by
        unfold B
        rw [star_add, star_one, star_smul, star_trivial, star_mul, hk, neg_mul_neg]
    have hc : Commute B K :=
        (Commute.one_left K).add_left (((Commute.refl K).mul_left (Commute.refl K)).smul_left _)
    obtain ⟨R, hr, hs, hcomm, he⟩ := fixed (residual_bound K hk hb) hb' hc
    refine ⟨(2 : ℝ) • (1 - R), ?_, ?_, ((Commute.one_left K).sub_left hcomm).smul_left _, ?_⟩
    · rw [star_smul, star_trivial, star_sub, star_one, hs]
    · intro x
      have hh := (R.le_opNorm x).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
      have ht := (le_abs_self _).trans (abs_real_inner_le_norm x (R x))
      rw [one_mul] at hh
      rw [smul_apply, real_inner_smul_right,
          sub_apply, one_apply_eq_self, inner_sub_right,
          real_inner_self_eq_norm_sq]
      nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg x)]
    · have h : (1 - R) * (1 - R) = -((1 / 4 : ℝ) • (K * K)) := by
          rw [sub_mul, one_mul, mul_sub, mul_one]
          rw [show 1 - R - (R - R * R) = (1 + R * R) - (R + R) by abel, he]
          abel
      rw [smul_mul_assoc, mul_smul_comm, h, smul_neg, smul_neg, smul_smul, smul_smul]
      norm_num

end

end CNNAComparison.RealModulus
