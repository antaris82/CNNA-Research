import Rootless_Global.G88BranchNonemptyProgress

open ListOps

namespace LocalStar
namespace Rootless

/-- An interior junction on the actual computed hull forces a terminal
    on a branch different from the anchor branch. The witness comes from
    an actual separating edge incident to the junction. -/
theorem omegaComputedHullVertex_distinct_branch_witness
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (w : OmegaNode TreeN.zero)
    (hw : OmegaComputedHullVertex anchor vs w)
    (hnot : ¬ InL w vs) :
    ∃ x, InL x vs ∧ omegaBranchKey w x ≠ omegaBranchKey w anchor := by
  have hanchor : anchor ≠ w := by
    intro he
    rw [he] at ha
    exact hnot ha
  cases hk : omegaBranchKey w anchor with
  | center =>
      exact (hanchor ((omegaBranchKey_center_iff w anchor).mp hk)).elim
  | parent =>
      have hout : ¬ OmegaInCone TreeN.zero w anchor :=
        (omegaBranchKey_parent_iff_outside_cone w anchor).mp hk
      have hsep : omegaEdgeSeparatesTerminals
          (omegaParent TreeN.zero w) (omegaIncoming TreeN.zero w) anchor w := by
        simp only [omegaEdgeSeparatesTerminals, omegaStep_parent]
        exact Or.inl ⟨hout, ⟨[], rfl⟩⟩
      have hed : InL (omegaParent TreeN.zero w, omegaIncoming TreeN.zero w)
          (omegaComputedTerminalHullEdges anchor vs) :=
        omegaComputedHullVertex_separation_subset anchor vs w hw
          (omegaParent TreeN.zero w, omegaIncoming TreeN.zero w) hsep
      obtain ⟨x, hx, hcross⟩ :=
        (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs _).mp hed
      have hinside : OmegaInCone TreeN.zero w x := by
        simp only [omegaEdgeSeparatesTerminals, omegaStep_parent] at hcross
        cases hcross with
        | inl h => exact h.2
        | inr h => exact (hout h.1).elim
      refine ⟨x, hx, ?_⟩
      intro hparent
      exact ((omegaBranchKey_parent_iff_outside_cone w x).mp hparent) hinside
  | child c =>
      have hin : OmegaInCone TreeN.zero (omegaStep TreeN.zero w c) anchor :=
        (omegaBranchKey_child_iff_cone w anchor c).mp hk
      have hsep : omegaEdgeSeparatesTerminals w c anchor w :=
        Or.inr ⟨hin, omega_not_inCone_child_parent TreeN.zero w c⟩
      have hed : InL (w, c) (omegaComputedTerminalHullEdges anchor vs) :=
        omegaComputedHullVertex_separation_subset anchor vs w hw (w, c) hsep
      obtain ⟨x, hx, hcross⟩ :=
        (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs _).mp hed
      have hout : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero w c) x := by
        cases hcross with
        | inl h => exact (h.1 hin).elim
        | inr h => exact h.2
      refine ⟨x, hx, ?_⟩
      intro hchild
      exact hout ((omegaBranchKey_child_iff_cone w x c).mp hchild)

/-- An interior junction realizes two distinct, non-central branch keys.
    In particular, the two represented branch hulls are nonempty by G88. -/
theorem omegaComputedHullVertex_two_noncentral_branches
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (w : OmegaNode TreeN.zero)
    (hw : OmegaComputedHullVertex anchor vs w)
    (hnot : ¬ InL w vs) :
    ∃ key other, key ≠ other ∧
      key ≠ OmegaBranchKey.center ∧ other ≠ OmegaBranchKey.center ∧
      (∃ x, InL x (omegaBranchGroup w key vs)) ∧
      (∃ y, InL y (omegaBranchGroup w other vs)) := by
  obtain ⟨y, hy, hdiff⟩ :=
    omegaComputedHullVertex_distinct_branch_witness anchor vs ha w hw hnot
  have hanchor : omegaBranchKey w anchor ≠ OmegaBranchKey.center := by
    intro h
    have he := (omegaBranchKey_center_iff w anchor).mp h
    rw [he] at ha
    exact hnot ha
  have hykey : omegaBranchKey w y ≠ OmegaBranchKey.center := by
    intro h
    have he := (omegaBranchKey_center_iff w y).mp h
    rw [he] at hy
    exact hnot hy
  exact ⟨omegaBranchKey w anchor, omegaBranchKey w y,
    Ne.symm hdiff, hanchor, hykey,
    ⟨anchor, omegaBranchGroup_complete w anchor vs ha⟩,
    ⟨y, omegaBranchGroup_complete w y vs hy⟩⟩

/-- A junction on the computed hull, absent from the terminals, forces
    two actually represented, nonempty, edge-disjoint branch hulls. -/
theorem omegaComputedHullVertex_two_nonempty_branch_hulls
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (w : OmegaNode TreeN.zero)
    (hw : OmegaComputedHullVertex anchor vs w)
    (hnot : ¬ InL w vs) :
    ∃ key other, key ≠ other ∧
      (∃ e, InL e (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) ∧
      (∃ f, InL f (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs))) := by
  obtain ⟨key, other, hne, hk, ho, ⟨x, hx⟩, ⟨y, hy⟩⟩ :=
    omegaComputedHullVertex_two_noncentral_branches anchor vs ha w hw hnot
  exact ⟨key, other, hne,
    omegaBranchGroup_hull_nonempty_of_noncenter w vs key hk x hx,
    omegaBranchGroup_hull_nonempty_of_noncenter w vs other ho y hy⟩

end Rootless
end LocalStar
