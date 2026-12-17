import Bridge.RootBlock.CL56Orientation
import Bridge.StrongClosure.NativeStrongClosureLower
import Mathlib.Tactic
-- CL-56 (claim 37eac0dc52eb472bb27186616daf6867): accepted candidate file candidates/CL-56/37eac0dc52eb472bb27186616daf6867/CL56Classify.lean, body verbatim; integrated as comparison module Bridge.RootBlock.CL56Classify.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open InnerProductSpace NormedSpace CNNAComparison.PrimitiveClosure

namespace CL56Closure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

private theorem pairWords_det {ι : Type*} {e : ι → E} (hu : ∀ i, e i ≠ 0) :
    ∀ g ∈ pairWords e, isodet g = 1 := by
    intro g hg
    change g ∈ (isodet (E := E)).ker
    refine ((Subgroup.closure_le (isodet (E := E)).ker).mpr ?_) hg
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change isodet (lineMirror (e j) * lineMirror (e i)) = 1
    rw [map_mul,lineMirror_det (hu j),lineMirror_det (hu i),← mul_pow]
    norm_num

omit [FiniteDimensional ℝ E] in
private theorem unit_ne_zero {u : E} (h : inner ℝ u u = 1) : u ≠ 0 := by
    intro hz
    rw [hz,inner_zero_left] at h
    exact zero_ne_one h

theorem pairWords_contains_SO_of_small_overlaps {ι : Type*} [Nontrivial E]
    (e : ι → E) (q : ℚ) (hl : -(1/2 : ℝ) < (q : ℝ)) (hh : (q : ℝ) < 0)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = (q : ℝ))
    (ht : Submodule.span ℝ (Set.range e) = ⊤)
    (g : E ≃ₗᵢ[ℝ] E) (hg : isodet g = 1) :
    (g : E →L[ℝ] E) ∈ groupNormClosure (pairWords e) := by
    classical
    let M := groupNormClosure (pairWords e)
    have hM : IsClosed (M : Set (E →L[ℝ] E)) := Submonoid.isClosed_topologicalClosure _
    have hpair (i j : ι) : ExpControlled M (planeWedge (e i) (e j)) := by
        by_cases hij : i = j
        · subst j
          intro t
          unfold planeWedge
          rw [sub_self,smul_zero,exp_zero]
          exact M.one_mem
        · have hs := ho i j hij
          apply ordered_pair_wedge_control M hM (hu i) (hu j) q hs (hs.symm ▸ hl) (hs.symm ▸ hh)
          intro n
          apply mem_groupNormClosure_of_mem
          exact (pairWords e).zpow_mem (Subgroup.subset_closure ⟨(i,j),rfl⟩) n
    have extend (x : E) (hx : ∀ i, ExpControlled M (planeWedge x (e i))) (y : E) :
        ExpControlled M (planeWedge x y) := by
        have hspan : Submodule.span ℝ (Set.range e) ≤ controlledRightSpace M hM x := by
            apply Submodule.span_le.mpr
            rintro _ ⟨i,rfl⟩
            exact hx i
        apply hspan
        rw [ht]
        exact Submodule.mem_top
    have hcontrol (x y : E) : ExpControlled M (planeWedge x y) :=
        extend x (fun i => expControlled_close_swap (extend (e i) (hpair i) x)) y
    have hhg := determinant_one_mem_of_normal_pairs (normControlledUnitaryGroup M)
        (fun a b ha hb => normalMirrorPair_mem_normControlledUnitaryGroup M hcontrol ha hb) hg
    exact hhg.1

theorem pairWords_SO_iff_of_small_overlaps {ι : Type*} [Nontrivial E]
    (e : ι → E) (q : ℚ) (hl : -(1/2 : ℝ) < (q : ℝ)) (hh : (q : ℝ) < 0)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = (q : ℝ))
    (ht : Submodule.span ℝ (Set.range e) = ⊤)
    (g : E ≃ₗᵢ[ℝ] E) :
    (g : E →L[ℝ] E) ∈ groupNormClosure (pairWords e) ↔ isodet g = 1 := by
    constructor
    · exact det_one_of_groupNormClosure (pairWords_det (fun i => unit_ne_zero (hu i)))
    · exact pairWords_contains_SO_of_small_overlaps e q hl hh hu ho ht g

theorem allWords_iff_of_small_overlaps {ι : Type*} [Nonempty ι] [Nontrivial E]
    (e : ι → E) (q : ℚ) (hl : -(1/2 : ℝ) < (q : ℝ)) (hh : (q : ℝ) < 0)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = (q : ℝ))
    (ht : Submodule.span ℝ (Set.range e) = ⊤)
    (g : E ≃ₗᵢ[ℝ] E) :
    (g : E →L[ℝ] E) ∈ groupNormClosure (allWords e) ↔
      (Even (Module.finrank ℝ E - 1) → isodet g = 1) := by
    have hlow (g : E ≃ₗᵢ[ℝ] E) (hg : isodet g = 1) :
        (g : E →L[ℝ] E) ∈ groupNormClosure (allWords e) :=
        groupNormClosure_monotone (pairWords_le_allWords e)
            (pairWords_contains_SO_of_small_overlaps e q hl hh hu ho ht g hg)
    by_cases h : Even (Module.finrank ℝ E - 1)
    · rw [iff_true_intro h,true_implies]
      refine ⟨det_one_of_groupNormClosure ?_, hlow g⟩
      intro k hk
      change k ∈ (isodet (E := E)).ker
      refine ((Subgroup.closure_le (isodet (E := E)).ker).mpr ?_) hk
      rintro _ ⟨i,rfl⟩
      change isodet (lineMirror (e i)) = 1
      rw [lineMirror_det (unit_ne_zero (hu i)),h.neg_one_pow]
    · have hrev : (g : E →L[ℝ] E) ∈ groupNormClosure (allWords e) := by
        obtain ⟨i⟩ := ‹Nonempty ι›
        apply all_components_of_one_reversing _ hlow (k := lineMirror (e i)) _ _ g
        · rw [lineMirror_det (unit_ne_zero (hu i)), (Nat.not_even_iff_odd.mp h).neg_one_pow]
        · exact mem_groupNormClosure_of_mem (Subgroup.subset_closure ⟨i,rfl⟩)
      exact ⟨fun _ h' => (h h').elim,fun _ => hrev⟩

end CL56Closure
