import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/ba5a86def4f54914a5204c035254922b/FiniteOrientation.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.FiniteOrientation.
-- No import line was renamed; all other lines are unchanged.

open Module

namespace CNNAComparison.C104Orientation

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

def hyperReflection (W : Submodule ℝ V) : V →ₗ[ℝ] V :=
    Wᗮ.reflection.toLinearMap

theorem hyper_reflection_det (W : Submodule ℝ V) :
        LinearMap.det (hyperReflection W) = (-1 : ℝ) ^ finrank ℝ W := by
    rw [hyperReflection, Submodule.det_reflection, Submodule.orthogonal_orthogonal]

theorem split_word_det (u : List ((V →ₗ[ℝ] V) × Submodule ℝ V)) :
        LinearMap.det ((u.map fun k => k.1 * hyperReflection k.2).prod) =
            LinearMap.det ((u.map Prod.fst).prod) *
                (-1 : ℝ) ^ (u.map fun k => finrank ℝ k.2).sum := by
    induction u with
    | nil => simp
    | cons a u ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
            hyper_reflection_det, pow_add] at ih ⊢
        rw [ih]
        ring

theorem no_unit_line_if_tail_even
        (u : List ((V →ₗ[ℝ] V) × Submodule ℝ V))
        (ht : (u.map Prod.fst).prod = 1)
        (he : Even (u.map fun k => finrank ℝ k.2).sum)
        {v : V} (hv : v ≠ 0) :
        (u.map fun k => k.1 * hyperReflection k.2).prod ≠
            hyperReflection (ℝ ∙ v) := by
    intro h
    have d := split_word_det u
    rw [h, ht, map_one, one_mul, he.neg_pow, one_pow,
        hyper_reflection_det, finrank_span_singleton hv, pow_one] at d
    norm_num at d

theorem shallow_rank_parity {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
        (q ^ d - 1) % 2 = (q + 1) % 2 := by
    have hp : 0 < q ^ d := Nat.pow_pos hq
    have h := Nat.even_pow' (Nat.ne_of_gt hd) (m := q)
    rw [Nat.even_iff, Nat.even_iff] at h
    omega

private def oddArity (a : ℕ × ℕ) : Bool := a.1 % 2 == 1

theorem shallow_rank_sum_parity (l : List (ℕ × ℕ))
        (hl : ∀ a ∈ l, 0 < a.1 ∧ 0 < a.2) :
        ((l.map fun a => a.1 ^ a.2 - 1).sum) % 2 =
            (l.length + l.countP oddArity) % 2 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
        have ha := hl a List.mem_cons_self
        have hpar := shallow_rank_parity ha.1 ha.2
        have hi := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
        by_cases h : a.1 % 2 = 1
        · have hb : oddArity a = true := by simp [oddArity, h]
          rw [hb, ite_eq_left rfl]
          omega
        · have hb : oddArity a = false := by simp [oddArity, h]
          rw [hb]
          change (a.1 ^ a.2 - 1 + (l.map fun a => a.1 ^ a.2 - 1).sum) % 2 =
              (l.length + 1 + l.countP oddArity) % 2
          omega

end

end CNNAComparison.C104Orientation

#print axioms CNNAComparison.C104Orientation.hyper_reflection_det
#print axioms CNNAComparison.C104Orientation.split_word_det
#print axioms CNNAComparison.C104Orientation.no_unit_line_if_tail_even
#print axioms CNNAComparison.C104Orientation.shallow_rank_parity
#print axioms CNNAComparison.C104Orientation.shallow_rank_sum_parity
