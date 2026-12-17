import Bridge.ReflectionNoWord.ActualShallowRank
import Mathlib.Tactic.Module
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/RebasedFrontier.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.RebasedFrontier.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CSR CRing TField TreeR
open scoped CNNAComparison.OmegaPair

namespace CNNAComparison.C104Rank

open OmegaPair C104Orientation

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "V" => RealCore
local notation "C" => fun b => Child (r248Arity b)

def actualRebase (v p : N) : V v ≃ₗ[ℝ] V p where
    toFun := omegaHaarCompletion_rebase v p
    invFun := omegaHaarCompletion_rebase p v
    left_inv x := (omegaHaarCompletion_rebase_comp v p v x).trans (omegaHaarCompletion_rebase_id v x)
    right_inv x := (omegaHaarCompletion_rebase_comp p v p x).trans (omegaHaarCompletion_rebase_id p x)
    map_add' x y := omegaHaarCompletion_rebase_add v p x y
    map_smul' t x := omegaHaarCompletion_rebase_scale v p x (realInput t)

def actualTailAt (p v : N) (b : TreeN) (d : ℕ) : V p →ₗ[ℝ] V p :=
    ∑ π ∈ wordsOfLen (α := C b) d, actualCut p (r249Deep v b b π)

def actualShallowAt (p v : N) (b : TreeN) (d : ℕ) : V p →ₗ[ℝ] V p :=
    actualCut p (r249Base v b) - actualTailAt p v b d

theorem rebase_cut_apply (v p : N) (a : OmegaHaarAnchorIndex) (x : V v) :
        actualCut p a (actualRebase v p x) = actualRebase v p (actualCut v a x) :=
    (omegaHaarCompletion_reminimize_rebase v p a x).symm

theorem rebase_shallow_apply (v p : N) (b : TreeN) (d : ℕ) (x : V v) :
        actualShallowAt p v b d (actualRebase v p x) =
            actualRebase v p (shallowCut v b d x) := by
    simp only [actualShallowAt, shallowCut, LinearMap.sub_apply, map_sub, rebase_cut_apply,
        actualTailAt, frontierTail, LinearMap.sum_apply, map_sum]

theorem rebased_shallow_range (p v : N) (b : TreeN) (d : ℕ) :
        LinearMap.range (actualShallowAt p v b d) =
            (LinearMap.range (shallowCut v b d)).map (actualRebase v p).toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨t, rfl⟩ := (actualRebase v p).surjective x
      exact ⟨shallowCut v b d t, ⟨t,rfl⟩, (rebase_shallow_apply v p b d t).symm⟩
    · rintro ⟨z,⟨x,hx⟩,hz⟩
      refine ⟨actualRebase v p x, ?_⟩
      rw [rebase_shallow_apply, hx]
      exact hz

theorem actual_shallow_rank_at (p v : N) (b : TreeN) (d : ℕ) :
        Module.finrank ℝ (LinearMap.range (actualShallowAt p v b d)) =
            IndexPort.count (r248Arity b) ^ d - 1 := by
    rw [rebased_shallow_range, LinearEquiv.finrank_map_eq,
        shallow_cut_rank v b d (Child.first (TreeN.zero_lt_succ (TreeN.succ b)))]

theorem actual_tail_symmetric (p v : N) (b : TreeN) (d : ℕ) :
        (actualTailAt p v b d).IsSymmetric := by
    intro x y
    simp only [actualTailAt, LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl (fun π _ => actual_cut_symmetric p _ x y)

theorem actual_shallow_projection_at (p v : N) (b : TreeN) (d : ℕ) :
        (actualShallowAt p v b d).IsSymmetricProjection := by
    refine ⟨?_, (actual_cut_symmetric p _).sub (actual_tail_symmetric p v b d)⟩
    change actualShallowAt p v b d * actualShallowAt p v b d = actualShallowAt p v b d
    ext y
    obtain ⟨x,rr⟩ := (actualRebase v p).surjective y
    change actualShallowAt p v b d (actualShallowAt p v b d y) = actualShallowAt p v b d y
    rw [← rr, rebase_shallow_apply, rebase_shallow_apply]
    have h := (shallow_cut_projection v b d
        (Child.first (TreeN.zero_lt_succ (TreeN.succ b)))).isIdempotentElem
    exact congrArg (fun T : V v →ₗ[ℝ] V v => actualRebase v p (T x)) h

theorem actual_shallow_fixed_at (p v : N) (b : TreeN) (d : ℕ) (y : V p) :
        actualCut p (r249Base v b) (actualShallowAt p v b d y) = actualShallowAt p v b d y := by
    obtain ⟨x,rr⟩ := (actualRebase v p).surjective y
    rw [← rr, rebase_shallow_apply, rebase_cut_apply, shallow_cut_fixed_in_sector]

theorem actual_tail_projection_at (p v : N) (b : TreeN) (d : ℕ) :
        (actualTailAt p v b d).IsSymmetricProjection := by
    have hc : (actualCut p (r249Base v b)).IsSymmetricProjection := by
        refine ⟨?_, actual_cut_symmetric p _⟩
        change actualCut p (r249Base v b) * actualCut p (r249Base v b) = actualCut p (r249Base v b)
        ext x
        exact actual_cut_idempotent p _ x
    have hh : LinearMap.range (actualShallowAt p v b d) ≤ LinearMap.range (actualCut p (r249Base v b)) := by
        rintro _ ⟨x,rfl⟩
        exact ⟨actualShallowAt p v b d x, actual_shallow_fixed_at p v b d x⟩
    have hp := LinearMap.IsSymmetricProjection.sub_of_range_le_range
        (actual_shallow_projection_at p v b d) hc hh
    rwa [actualShallowAt, sub_sub_cancel] at hp

theorem actual_tail_shallow_disjoint (p v : N) (b : TreeN) (d : ℕ) (x : V p) :
        actualTailAt p v b d (actualShallowAt p v b d x) = 0 := by
    let T := actualTailAt p v b d
    let E := actualShallowAt p v b d
    have ht : T = actualCut p (r249Base v b) - E := by
        unfold T E actualShallowAt
        rw [sub_sub_cancel]
    have hE := congrArg (fun f : V p →ₗ[ℝ] V p => f x)
        (actual_shallow_projection_at p v b d).isIdempotentElem
    change E (E x) = E x at hE
    change T (E x) = 0
    rw [ht, LinearMap.sub_apply, actual_shallow_fixed_at, hE, _root_.sub_self]

theorem normalized_letter_frontier_factor (p v : N) (b : TreeN) (d : ℕ) :
        (1 - (2 : ℝ) • actualCut p (r249Base v b)) =
            (1 - (2 : ℝ) • actualTailAt p v b d) * (1 - (2 : ℝ) • actualShallowAt p v b d) := by
    ext x
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, Module.End.mul_apply,
        map_sub, map_smul, actual_tail_shallow_disjoint, smul_zero, _root_.sub_zero]
    have h : actualTailAt p v b d x + actualShallowAt p v b d x = actualCut p (r249Base v b) x := by
        unfold actualShallowAt
        rw [LinearMap.sub_apply]
        abel
    rw [← h, smul_add]
    abel

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.rebase_shallow_apply
#print axioms CNNAComparison.C104Rank.rebased_shallow_range
#print axioms CNNAComparison.C104Rank.actual_shallow_rank_at
#print axioms CNNAComparison.C104Rank.actual_shallow_projection_at
#print axioms CNNAComparison.C104Rank.actual_tail_projection_at
#print axioms CNNAComparison.C104Rank.actual_tail_shallow_disjoint
#print axioms CNNAComparison.C104Rank.normalized_letter_frontier_factor
