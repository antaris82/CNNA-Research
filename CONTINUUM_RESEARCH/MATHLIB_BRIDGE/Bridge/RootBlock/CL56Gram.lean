import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
-- CL-56 (claim 37eac0dc52eb472bb27186616daf6867): accepted candidate file candidates/CL-56/4e2a7a463acf4fa5b9948ef91b1a21ea/CL56Gram.lean, body verbatim; integrated as comparison module Bridge.RootBlock.CL56Gram.
-- No import line was renamed; all other lines are unchanged.

open scoped BigOperators

namespace CL56

noncomputable section

def gram {n : ℕ} (p : ℝ) (i j : Fin n) : ℝ :=
  (if i = j then p else 0) / (p - 1) - 1 / (p - 1)

private theorem pick {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∑ j, if i = j then f j else 0) = f i := by
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb)]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem gram_mul {n : ℕ} (p : ℝ) (a : Fin n → ℝ) (i : Fin n) :
    (∑ j, gram p i j * a j) = (p * a i - ∑ j, a j) / (p - 1) := by
  simp only [gram, sub_mul, Finset.sum_sub_distrib, ite_div, zero_div, ite_mul,
    zero_mul, pick, ← Finset.mul_sum]
  ring

theorem gram_kernel_deleted {n : ℕ} (a : Fin n → ℝ)
    (h : ∀ i : Fin n, (∑ j, gram ((n : ℝ) + 1) i j * a j) = 0) : a = 0 := by
  cases n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n =>
    let s : ℝ := ∑ j, a j
    have hi (i : Fin (n+1)) : ((↑(n+1 : ℕ) : ℝ) + 1) * a i = s := by
      have hh := h i
      rw [gram_mul, add_sub_cancel_right] at hh
      have hn : (↑(n+1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right hn)
    have hs : ((↑(n+1 : ℕ) : ℝ) + 1) * s = (↑(n+1 : ℕ) : ℝ) * s := by
      change _ * (∑ j, a j) = _
      rw [Finset.mul_sum]
      simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hz : s = 0 := by linarith
    funext i
    have ht := hi i
    rw [hz] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by positivity)

theorem gram_kernel_full {n : ℕ} (hn : 1 < n) (a : Fin n → ℝ) :
    (∀ i : Fin n, (∑ j, gram (n : ℝ) i j * a j) = 0) ↔
      ∃ t : ℝ, ∀ i, a i = t := by
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hc : (n : ℝ) - 1 ≠ 0 := by linarith
  constructor
  · intro h
    refine ⟨(∑ j, a j) / (n : ℝ), fun i => ?_⟩
    have hh := h i
    rw [gram_mul] at hh
    have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right hc)
    apply (eq_div_iff hn0).2
    rw [mul_comm]
    exact he
  · rintro ⟨t, h⟩ i
    rw [gram_mul]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self, zero_div]

def wedge {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => (if k = i ∧ l = j then 1 else 0) - (if k = j ∧ l = i then 1 else 0)

theorem wedge_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, A j i = -A i j) :
    ∀ k l, (∑ i, ∑ j, A i j * wedge i j k l) = 2 * A k l := by
  intro k l
  have one (a b : Fin n) :
      (∑ i, ∑ j, if a = i ∧ b = j then A i j else 0) = A a b := by
    rw [Finset.sum_eq_single a]
    · simp only [true_and, pick]
    · intro i _ hi
      simp only [show ¬ a = i from Ne.symm hi, false_and, ite_false, Finset.sum_const_zero]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  simp only [wedge, mul_sub, mul_ite, mul_zero, mul_one, Finset.sum_sub_distrib]
  rw [one]
  have heq : (∑ i, ∑ j, if k = j ∧ l = i then A i j else 0)
      = ∑ i, ∑ j, if l = i ∧ k = j then A i j else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [and_comm]
  rw [heq,one,h k l]
  ring

theorem skew_transport {n : ℕ}
    (G Q S : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.transpose = Q) (hQG : Q * G = 1) (hGQ : G * Q = 1)
    (hS : S.transpose * G = -(G * S)) :
    (S * Q).transpose = -(S * Q) := by
  rw [Matrix.transpose_mul,hQ]
  calc
    Q * S.transpose = (Q * S.transpose) * (G * Q) := by rw [hGQ,mul_one]
    _ = Q * (S.transpose * G) * Q := by noncomm_ring
    _ = Q * (-(G * S)) * Q := by rw [hS]
    _ = -((Q * G) * S * Q) := by noncomm_ring
    _ = -(S * Q) := by rw [hQG,one_mul]

def axisSign (n : ℕ) (i : Fin (n+1)) : ℝ :=
  if i = 0 then 1 else -1

theorem axis_det (n : ℕ) :
    Matrix.det (Matrix.diagonal (axisSign n)) = (-1 : ℝ)^n := by
  rw [Matrix.det_diagonal,Fin.prod_univ_succ]
  simp only [axisSign,ite_true,Fin.succ_ne_zero,ite_false,one_mul,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem pair_trace_nonintegral (p : ℕ) (hp : 4 ≤ p) (z : ℤ) :
    (-2 : ℝ) / ((p : ℝ)-1) ≠ (z : ℝ) := by
  intro h
  have h4 : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : (0 : ℝ) < p-1 := by linarith
  have hhi : (z : ℝ) < 0 := by
    rw [← h]
    exact div_neg_of_neg_of_pos (by norm_num) hden
  have hlo : (-1 : ℝ) < (z : ℝ) := by
    rw [← h]
    apply (lt_div_iff₀ hden).2
    linarith
  have hi : z < 0 := by exact_mod_cast hhi
  have lo : -1 < z := by exact_mod_cast hlo
  omega

theorem arity_sign (p : ℕ) :
    (-1 : ℝ) ^ (p - 2) = if Even (p - 2) then 1 else -1 := by
  split
  · next h => exact h.neg_one_pow
  · next h => exact (Nat.not_even_iff_odd.mp h).neg_one_pow

end
end CL56
