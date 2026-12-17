import Bridge.HeightKMS.KMSCutBound
import Phase3_0212.CompletedBranchingRelations
import Rootless_Global.G552HaarCompletionProjectionLaws
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Analysis.SpecialFunctions.Sqrt
-- CL-25 (claim 0798d1711b6a46518f121147d14d4d25): accepted candidate file candidates/CL-25/0798d1711b6a46518f121147d14d4d25/ActualHeight.lean, body verbatim; integrated as comparison module Bridge.HeightKMS.ActualHeight.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

namespace CNNAComparison.CL25

open LocalStar LocalStar.Rootless ListOps
open scoped BigOperators

noncomputable section

variable {A E : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [AddCommGroup E] [Module ℝ E]

structure BranchingComparison (p : OmegaNode TreeN.zero) where
    act : A →ₐ[ℝ] Module.End ℝ E
    embed : OmegaHaarNamedEnergyCompletion p → E
    faithful : ∀ a b, (∀ x, act a (embed x) = act b (embed x)) → a = b
    zero : embed (omegaHaarCompletion_zero p) = 0
    add : ∀ x y, embed (omegaHaarCompletion_add p x y) = embed x + embed y
    child : TreeN → A
    child_act : ∀ c x, act (child c) (embed x) = embed (cl22Child p c x)
    back_act : ∀ c x, act (star (child c)) (embed x) = embed (cl22Back p c x)
    translation : A
    forward_act : ∀ x, act translation (embed x) = embed (p3selTransport (-TreeZ.oneZ) p x)
    reverse_act : ∀ x, act (star translation) (embed x) = embed (p3selTransport TreeZ.oneZ p x)
    cut : OmegaHaarAnchorIndex → A
    cut_act : ∀ a x, act (cut a) (embed x) = embed (omegaHaarCompletion_reminimize p a x)
    cut_adjoint : ∀ a, star (cut a) = cut a

variable {p : OmegaNode TreeN.zero} (C : BranchingComparison (A := A) (E := E) p)

theorem comparison_child_iso (c : TreeN) : star (C.child c) * C.child c = 1 := by
    apply C.faithful
    intro x
    simp only [map_mul, map_one, Module.End.mul_apply, Module.End.one_apply, C.child_act, C.back_act,
        cl22_back_child]

theorem comparison_child_orthogonal (c d : TreeN) (hcd : d ≠ c) :
        star (C.child c) * C.child d = 0 := by
    apply C.faithful
    intro x
    simp only [map_mul, map_zero, LinearMap.zero_apply, Module.End.mul_apply, C.child_act, C.back_act,
        cl22_back_child_other p c d hcd, C.zero]

theorem comparison_translation_unitary :
        star C.translation * C.translation = 1 ∧ C.translation * star C.translation = 1 := by
    constructor
    · apply C.faithful
      intro x
      simp only [map_mul, map_one, Module.End.mul_apply, Module.End.one_apply, C.forward_act,
          C.reverse_act, p3sel_transport_right_inverse]
    · apply C.faithful
      intro x
      simp only [map_mul, map_one, Module.End.mul_apply, Module.End.one_apply, C.forward_act, C.reverse_act]
      have h := p3sel_transport_right_inverse (-TreeZ.oneZ) p x
      change p3selTransport (-TreeZ.oneZ) p (p3selTransport TreeZ.oneZ p x) = x at h
      rw [h]

theorem actual_no_common_height_KMS (φ : State A) (β : ℝ) (c d : TreeN) (hcd : d ≠ c)
        (ht : HeightBalance φ β C.translation) (hc : HeightBalance φ β (C.child c))
        (hd : HeightBalance φ β (C.child d)) : False := by
    have hu := comparison_translation_unitary C
    exact no_common_height_balance φ β _ _ _ hu.1 hu.2
        (comparison_child_iso C c) (comparison_child_iso C d)
        (comparison_child_orthogonal C c d hcd) ht hc hd

def branchSum (C : BranchingComparison (A := A) (E := E) p) : List TreeN → A
    | [] => 0
    | i :: l => C.child i + branchSum C l

private theorem sum_back_eval (l : List TreeN) (x : OmegaHaarNamedEnergyCompletion p) :
        C.act (star (branchSum C l)) (C.embed x) = C.embed (cl24BackSum p x l) := by
    induction l with
    | nil => simp only [branchSum, star_zero, map_zero, LinearMap.zero_apply, cl24BackSum, C.zero]
    | cons i l ih =>
      simp only [branchSum, star_add, map_add, LinearMap.add_apply, C.back_act, ih, cl24BackSum, C.add]

theorem comparison_cut_kirchhoff (a : OmegaHaarAnchorIndex) :
        star (branchSum C (omegaSelectedChildIndices (TreeN.succ a.b))) * C.cut a = C.cut a := by
    apply C.faithful
    intro x
    simp only [map_mul, Module.End.mul_apply, C.cut_act, sum_back_eval, cl24_projected_kirchhoff]

theorem comparison_cut_projection (a : OmegaHaarAnchorIndex) : C.cut a * C.cut a = C.cut a := by
    apply C.faithful
    intro x
    simp only [map_mul, Module.End.mul_apply, C.cut_act, omegaHaarCompletion_reminimize_idem]

private theorem sum_back_off (l : List TreeN) (i : TreeN) (hi : ¬ InL i l) :
        star (branchSum C l) * C.child i = 0 := by
    induction l with
    | nil => rw [branchSum, star_zero, zero_mul]
    | cons j l ih =>
      have hij : i ≠ j := fun e => hi (Or.inl e)
      have hl : ¬ InL i l := fun e => hi (Or.inr e)
      rw [branchSum, star_add, add_mul, comparison_child_orthogonal C j i hij, ih hl, zero_add]

theorem comparison_branch_norm (l : List TreeN) (h : NodupL l) :
        star (branchSum C l) * branchSum C l = (l.length : ℝ) • (1 : A) := by
    induction l with
    | nil => simp only [branchSum, star_zero, zero_mul, List.length_nil, Nat.cast_zero, zero_smul]
    | cons i l ih =>
      have hx := sum_back_off C l i h.1
      have hy : star (C.child i) * branchSum C l = 0 := by
        simpa only [star_mul, star_star, star_zero] using congrArg star hx
      rw [branchSum, star_add, add_mul, mul_add, mul_add, comparison_child_iso, hx, hy,
          add_zero, zero_add, ih h.2, List.length_cons, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
          add_comm]

variable [StarModule ℝ A]

def normalizedBranch (a : OmegaHaarAnchorIndex) (r : ℝ) :=
    r • branchSum C (omegaSelectedChildIndices (TreeN.succ a.b))

theorem actual_joint_KMS_cut_bound (φ : State A) (a : OmegaHaarAnchorIndex) (r : ℝ)
        (hm : 1 < (omegaSelectedChildIndices (TreeN.succ a.b)).length)
        (hr : r*r = 1 / ((omegaSelectedChildIndices (TreeN.succ a.b)).length : ℝ))
        (hMom : DiagonalMoments φ (normalizedBranch C a r) (r*r)) :
        φ.eval (C.cut a) ≤
          (((omegaSelectedChildIndices (TreeN.succ a.b)).length : ℝ)-1) /
            (((omegaSelectedChildIndices (TreeN.succ a.b)).length : ℝ)+1) := by
    let m : ℝ := ((omegaSelectedChildIndices (TreeN.succ a.b)).length : ℝ)
    have hm' : 1 < m := by dsimp [m]; exact_mod_cast hm
    have hm0 : 0 < m := by linarith
    have hv : star (normalizedBranch C a r) * normalizedBranch C a r = 1 := by
        simp only [normalizedBranch, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
            comparison_branch_norm C _ (omegaSelectedChildIndices_nodup _), smul_smul]
        change (r * (r * m)) • (1 : A) = 1
        rw [← mul_assoc, hr, div_mul_cancel₀ _ (ne_of_gt hm0), one_smul]
    have hcut : star (normalizedBranch C a r) * C.cut a = r • C.cut a := by
        simp only [normalizedBranch, star_smul, star_trivial, smul_mul_assoc, comparison_cut_kirchhoff]
    have hlt : r*r < 1 := by rw [hr]; exact (div_lt_iff₀ hm0).mpr (by linarith)
    have h := joint_cut_bound φ _ _ r hlt hv (C.cut_adjoint a) (comparison_cut_projection C a) hcut hMom
    change φ.eval (C.cut a) ≤ (m-1)/(m+1)
    rw [hr] at h
    convert h using 1
    field_simp [ne_of_gt hm0]
    ring

end
end CNNAComparison.CL25

#print axioms CNNAComparison.CL25.comparison_cut_kirchhoff
#print axioms CNNAComparison.CL25.comparison_branch_norm
#print axioms CNNAComparison.CL25.actual_no_common_height_KMS
#print axioms CNNAComparison.CL25.actual_joint_KMS_cut_bound
