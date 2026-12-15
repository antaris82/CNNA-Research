import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Basic
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveInvolutionWords.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveInvolutionWords.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.PrimitiveClosure

variable {ι G : Type*} [Group G]

def involutionWord (r : ι → G) : List ι → G
    | [] => 1
    | a :: w => involutionWord r w * r a

theorem involutionWord_append (r : ι → G) (v w : List ι) :
    involutionWord r (v ++ w) = involutionWord r w * involutionWord r v := by
    induction v with
    | nil => simp only [List.nil_append, involutionWord, mul_one]
    | cons a v h => simp only [List.cons_append, involutionWord, h, mul_assoc]

theorem involutionWord_reverse (r : ι → G) (hr : ∀ a, r a * r a = 1) (w : List ι) :
    involutionWord r w.reverse = (involutionWord r w)⁻¹ := by
    induction w with
    | nil => simp only [List.reverse_nil, involutionWord, inv_one]
    | cons a w hw =>
        rw [List.reverse_cons, involutionWord_append, hw]
        simp only [involutionWord, one_mul, mul_inv_rev]
        have h : r a = (r a)⁻¹ := eq_inv_of_mul_eq_one_left (hr a)
        rw [← h]

def involutionWordsSubgroup (r : ι → G) (hr : ∀ a, r a * r a = 1) : Subgroup G where
    carrier := Set.range (involutionWord r)
    one_mem' := ⟨[], rfl⟩
    mul_mem' := by
        rintro x y ⟨w, rfl⟩ ⟨v, rfl⟩
        exact ⟨v ++ w, involutionWord_append r v w⟩
    inv_mem' := by
        rintro x ⟨w, rfl⟩
        exact ⟨w.reverse, involutionWord_reverse r hr w⟩

theorem generated_by_involutions_eq_finite_words (r : ι → G) (hr : ∀ a, r a * r a = 1) :
    Subgroup.closure (Set.range r) = involutionWordsSubgroup r hr := by
    apply le_antisymm
    · apply (Subgroup.closure_le (k := Set.range r) (K := involutionWordsSubgroup r hr)).mpr
      rintro x ⟨a, rfl⟩
      exact ⟨[a], one_mul _⟩
    · rintro x ⟨w, rfl⟩
      induction w with
      | nil => exact (Subgroup.closure _).one_mem
      | cons a w h =>
          exact (Subgroup.closure _).mul_mem h (Subgroup.subset_closure ⟨a, rfl⟩)

end CNNAComparison.PrimitiveClosure
