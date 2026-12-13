import Rootless_Global.G89HullForcesBranchSplit

open ListOps

namespace LocalStar
namespace Rootless

/-- The concatenation of all blocks is the union of one selected block
    and the concatenation of the blocks with every occurrence of that key
    excluded. Membership is stated without an enumeration-order claim. -/
theorem omegaBindL_except_mem {α β : Type} [DecidableEq α]
    (keys : List α) (f : α → List β) (key : α)
    (hk : InL key keys) (e : β) :
    InL e (bindL f keys) ↔
      InL e (appL (f key)
        (bindL (fun other => if other = key then [] else f other) keys)) := by
  constructor
  · intro he
    obtain ⟨other, ho, heo⟩ := (inL_bindL_iff f keys e).mp he
    by_cases hother : other = key
    · subst other
      exact inL_appL_left _ heo
    · apply inL_appL_right _
      apply (inL_bindL_iff
        (fun other => if other = key then [] else f other) keys e).mpr
      refine ⟨other, ho, ?_⟩
      rw [ite_eq_right hother]
      exact heo
  · intro he
    cases inL_appL_cases _ _ he with
    | inl he =>
        exact (inL_bindL_iff f keys e).mpr ⟨key, hk, he⟩
    | inr he =>
        obtain ⟨other, ho, heo⟩ :=
          (inL_bindL_iff
            (fun other => if other = key then [] else f other) keys e).mp he
        by_cases hother : other = key
        · subst other
          rw [ite_eq_left rfl] at heo
          exact heo.elim
        · have he' : InL e (f other) := by
            rw [ite_eq_right hother] at heo
            exact heo
          exact (inL_bindL_iff f keys e).mpr ⟨other, ho, he'⟩

/-- Strict decrease from a represented branch hull to the actual computed
    whole hull, provided another represented non-central branch exists.
    The complement is a list of *whole other branch hulls*, not an
    illegitimate new single branch. -/
theorem omegaBranchGroup_strict_count_of_other
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (w : OmegaNode TreeN.zero)
    (hw : OmegaComputedHullVertex anchor vs w)
    (key other : OmegaBranchKey)
    (hx : ∃ x, InL x (omegaBranchGroup w key vs))
    (hother : other ≠ key)
    (hothercenter : other ≠ OmegaBranchKey.center)
    (hy : ∃ y, InL y (omegaBranchGroup w other vs)) :
    TreeN.PathLT
      (countL (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
      (countL (omegaComputedTerminalHullEdges anchor vs)) := by
  let F : OmegaBranchKey → List (OmegaOrientedEdge TreeN.zero) :=
    fun k => omegaComputedTerminalHullEdges w (omegaBranchGroup w k vs)
  let K := omegaBranchKeys w vs
  let R := bindL (fun k => if k = key then [] else F k) K
  have hkey : InL key K := by
    obtain ⟨x, hx⟩ := hx
    obtain ⟨hxs, hxe⟩ := (omegaBranchGroup_mem_iff w x key vs).mp hx
    exact (omegaBranchKeys_mem_iff w vs key).mpr ⟨x, hxs, hxe⟩
  have hoth : InL other K := by
    obtain ⟨y, hy⟩ := hy
    obtain ⟨hys, hye⟩ := (omegaBranchGroup_mem_iff w y other vs).mp hy
    exact (omegaBranchKeys_mem_iff w vs other).mpr ⟨y, hys, hye⟩
  have hF : ∀ k, NodupL (F k) := by
    intro k
    exact omegaComputedTerminalHullEdges_nodup w (omegaBranchGroup w k vs)
  have hRpart : ∀ k, NodupL (if k = key then [] else F k) := by
    intro k
    by_cases hk : k = key
    · rw [ite_eq_left hk]
      exact trivial
    · rw [ite_eq_right hk]
      exact hF k
  have hRshared : ∀ k j e,
      InL e (if k = key then [] else F k) →
      InL e (if j = key then [] else F j) → k = j := by
    intro k j e he hf
    by_cases hk : k = key
    · rw [ite_eq_left hk] at he
      exact he.elim
    · by_cases hj : j = key
      · rw [ite_eq_left hj] at hf
        exact hf.elim
      · rw [ite_eq_right hk] at he
        rw [ite_eq_right hj] at hf
        exact omegaBranchGroup_hull_edges_same_key w vs k j e he hf
  have hR : NodupL R :=
    nodup_bindL (fun k => if k = key then [] else F k)
      (omegaBranchKeys_nodup w vs) hRpart hRshared
  have hdisjoint : ∀ e, InL e (F key) → InL e R → False := by
    intro e he hr
    obtain ⟨j, hj, hfj⟩ :=
      (inL_bindL_iff (fun j => if j = key then [] else F j) K e).mp hr
    by_cases hje : j = key
    · rw [ite_eq_left hje] at hfj
      exact hfj.elim
    · rw [ite_eq_right hje] at hfj
      exact hje (omegaBranchGroup_hull_edges_same_key w vs j key e hfj he)
  have hRne : ∃ e, InL e R := by
    obtain ⟨y, hy⟩ := hy
    obtain ⟨e, he⟩ := omegaBranchGroup_hull_nonempty_of_noncenter
      w vs other hothercenter y hy
    refine ⟨e, (inL_bindL_iff (fun j => if j = key then [] else F j) K e).mpr
      ⟨other, hoth, ?_⟩⟩
    rw [ite_eq_right hother]
    exact he
  have hfull : ∀ e, InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      InL e (bindL F K) := by
    intro e
    calc
      InL e (omegaComputedTerminalHullEdges anchor vs) ↔
        ∃ group, InL group (omegaComputedBranchGroups w vs) ∧
          InL e (omegaComputedTerminalHullEdges w group) :=
          omegaComputedHull_branchGroups_mem anchor vs ha w hw e
      _ ↔ InL e (bindL (omegaComputedTerminalHullEdges w)
            (omegaComputedBranchGroups w vs)) :=
          (inL_bindL_iff (omegaComputedTerminalHullEdges w)
            (omegaComputedBranchGroups w vs) e).symm
      _ ↔ InL e (bindL F K) := by
          unfold omegaComputedBranchGroups
          rw [omegaBindHull_mapBranchGroups w vs (omegaBranchKeys w vs)]
  have hsame : ∀ e, InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      InL e (appL (F key) R) := by
    intro e
    exact (hfull e).trans (omegaBindL_except_mem K F key hkey e)
  exact omegaListCount_strict_of_disjoint_union (F key) R
    (omegaComputedTerminalHullEdges anchor vs)
    (hF key) hR (omegaComputedTerminalHullEdges_nodup anchor vs)
    hdisjoint hRne hsame

/-- Every represented branch is strictly smaller than the complete computed
    hull when the junction is a genuine nonterminal hull vertex. -/
theorem omegaComputedHullVertex_each_branch_strict_count
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (w : OmegaNode TreeN.zero)
    (hw : OmegaComputedHullVertex anchor vs w)
    (hnot : ¬ InL w vs)
    (key : OmegaBranchKey) (hk : InL key (omegaBranchKeys w vs)) :
    TreeN.PathLT
      (countL (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
      (countL (omegaComputedTerminalHullEdges anchor vs)) := by
  obtain ⟨key₁, key₂, hdiff, hnon₁, hnon₂, hx₁, hx₂⟩ :=
    omegaComputedHullVertex_two_noncentral_branches anchor vs ha w hw hnot
  obtain ⟨x, hx, hkey⟩ := (omegaBranchKeys_mem_iff w vs key).mp hk
  have hxg : InL x (omegaBranchGroup w key vs) :=
    (omegaBranchGroup_mem_iff w x key vs).mpr ⟨hx, hkey⟩
  by_cases h : key = key₁
  · exact omegaBranchGroup_strict_count_of_other anchor vs ha w hw
      key key₂ (by exact ⟨x, hxg⟩)
      (by intro he; exact hdiff (h.symm.trans he.symm)) hnon₂ hx₂
  · exact omegaBranchGroup_strict_count_of_other anchor vs ha w hw
      key key₁ (by exact ⟨x, hxg⟩) (Ne.symm h) hnon₁ hx₁

end Rootless
end LocalStar
