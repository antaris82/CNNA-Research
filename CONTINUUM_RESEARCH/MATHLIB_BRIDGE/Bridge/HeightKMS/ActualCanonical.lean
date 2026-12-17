import Bridge.HeightKMS.ActualHeight
import Bridge.HeightKMS.CanonicalMoments
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Complex.Basic
-- CL-25 (claim 0798d1711b6a46518f121147d14d4d25): accepted candidate file candidates/CL-25/0798d1711b6a46518f121147d14d4d25/ActualCanonical.lean, body verbatim; integrated as comparison module Bridge.HeightKMS.ActualCanonical.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

namespace CNNAComparison.CL25

open LocalStar LocalStar.Rootless ListOps
open scoped BigOperators

noncomputable section

variable {A E : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [AddCommGroup E] [Module ℝ E]
variable {p : OmegaNode TreeN.zero} (C : BranchingComparison (A := A) (E := E) p)

def actualCutLabels (a : OmegaHaarAnchorIndex) : Finset TreeN :=
    (omegaSelectedChildIndices (TreeN.succ a.b)).toFinset

private theorem native_mem_iff {a : TreeN} {l : List TreeN} : InL a l ↔ a ∈ l := by
    induction l with
    | nil => simp only [InL, List.not_mem_nil]
    | cons c l ih => simp only [InL, ih, List.mem_cons]

private theorem native_nodup {l : List TreeN} (h : NodupL l) : l.Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons a l ih => exact List.nodup_cons.mpr ⟨fun hm => h.1 (native_mem_iff.mpr hm), ih h.2⟩

theorem actual_cut_card (a : OmegaHaarAnchorIndex) :
        (actualCutLabels a).card = (omegaSelectedChildIndices (TreeN.succ a.b)).length :=
    List.toFinset_card_of_nodup (native_nodup (omegaSelectedChildIndices_nodup _))

theorem actual_cut_two_le (a : OmegaHaarAnchorIndex) : 2 ≤ (actualCutLabels a).card := by
    apply Finset.Nontrivial.two_le_card
    have hz : TreeN.zero ∈ actualCutLabels a := by
        apply List.mem_toFinset.mpr
        exact native_mem_iff.mp ((omegaSelectedChildIndices_mem_iff _ _).mpr (TreeN.zero_lt_succ _))
    have ho : TreeN.succ TreeN.zero ∈ actualCutLabels a := by
        apply List.mem_toFinset.mpr
        apply native_mem_iff.mp
        apply (omegaSelectedChildIndices_mem_iff _ _).mpr
        exact TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)
    exact ⟨TreeN.zero, hz, TreeN.succ TreeN.zero, ho, by intro e; cases e⟩

private theorem list_branch_sum (l : List TreeN) :
        branchSum C l = (l.map C.child).sum := by
    induction l with
    | nil => rfl
    | cons c l ih => simp only [branchSum, List.map_cons, List.sum_cons, ih]

theorem actual_branch_orthogonal : ChildOrthogonal C.child := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [comparison_child_iso, ite_eq_left rfl]
    · rw [comparison_child_orthogonal C i j (Ne.symm h), ite_eq_right h]

theorem actual_branch_sum_finite (a : OmegaHaarAnchorIndex) :
        branchSum C (omegaSelectedChildIndices (TreeN.succ a.b)) =
            ∑ c ∈ actualCutLabels a, C.child c := by
    rw [list_branch_sum]
    exact (List.sum_toFinset _ (native_nodup (omegaSelectedChildIndices_nodup _))).symm

theorem actual_no_common_height_flow (φ : State A) (β : ℝ) (c d : TreeN) (hcd : d ≠ c)
        (analytic : ℂ → A → A)
        (hTransKMS : φ.eval (C.translation * star C.translation) =
            φ.eval (star C.translation * analytic ((β : ℂ) * Complex.I) C.translation))
        (hLeftKMS : φ.eval (C.child c * star (C.child c)) =
            φ.eval (star (C.child c) * analytic ((β : ℂ) * Complex.I) (C.child c)))
        (hRightKMS : φ.eval (C.child d * star (C.child d)) =
            φ.eval (star (C.child d) * analytic ((β : ℂ) * Complex.I) (C.child d)))
        (ht : analytic ((β : ℂ) * Complex.I) C.translation = Real.exp (-β) • C.translation)
        (hc : analytic ((β : ℂ) * Complex.I) (C.child c) = Real.exp (-β) • C.child c)
        (hd : analytic ((β : ℂ) * Complex.I) (C.child d) = Real.exp (-β) • C.child d) :
        False := by
    apply actual_no_common_height_KMS C φ β c d hcd
    · rwa [ht, mul_smul_comm, LinearMap.map_smul, smul_eq_mul] at hTransKMS
    · rwa [hc, mul_smul_comm, LinearMap.map_smul, smul_eq_mul] at hLeftKMS
    · rwa [hd, mul_smul_comm, LinearMap.map_smul, smul_eq_mul] at hRightKMS

variable [StarModule ℝ A]

theorem actual_canonical_KMS_cut_bound (φ : State A) (hs : ∀ a, φ.eval (star a) = φ.eval a)
        (a : OmegaHaarAnchorIndex) (Q : Finset TreeN) (hQ : Q.Nonempty)
        (hQa : Q ⊆ actualCutLabels a) (hφ : CanonicalRestrictedMoments φ C.child Q) :
        φ.eval (C.cut a) ≤ ((actualCutLabels a).card - (1:ℝ)) / ((actualCutLabels a).card + (1:ℝ)) := by
    let m : ℝ := ((actualCutLabels a).card : ℝ)
    have hm : 1 < (actualCutLabels a).card := actual_cut_two_le a
    have hm0 : 0 < m := by dsimp [m]; exact_mod_cast (Nat.zero_lt_of_lt hm)
    let r : ℝ := (Real.sqrt m)⁻¹
    have hr : r*r = 1/m := by
        dsimp only [r]
        rw [← mul_inv, Real.mul_self_sqrt hm0.le, one_div]
    have hlen : 1 < (omegaSelectedChildIndices (TreeN.succ a.b)).length := by
        rwa [← actual_cut_card]
    have hMom : DiagonalMoments φ (normalizedBranch C a r) (r*r) := by
        rw [normalizedBranch, actual_branch_sum_finite C a]
        exact canonical_implies_normalized_moments φ hs C.child (actual_branch_orthogonal C) _ _ hQ hQa hφ r
    rw [actual_cut_card]
    apply actual_joint_KMS_cut_bound C φ a r hlen _ hMom
    rwa [← actual_cut_card]

end
end CNNAComparison.CL25

#print axioms CNNAComparison.CL25.actual_cut_two_le
#print axioms CNNAComparison.CL25.actual_no_common_height_flow
#print axioms CNNAComparison.CL25.actual_canonical_KMS_cut_bound
