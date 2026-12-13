import Rootless_Ends.H1bBackwardEnd

namespace LocalStar
namespace Rootless

/-- A vertex reached from one first-child branch cannot belong to another
    first-child cone. This statement uses only the actual primitive parent
    and descendant operations, not a graph-end quotient. -/
theorem omega_child_cone_tag (axis : TreeN) (v : OmegaNode axis)
    (c d : TreeN) (w : Word TreeN)
    (h : OmegaInCone axis (omegaStep axis v c)
      (omegaDescend axis (omegaStep axis v d) w)) : c = d := by
  induction w with
  | nil =>
      have hs := omega_inCone_step_back_or_root axis
        (omegaStep axis v c) v d h
      cases hs with
      | inl hp =>
          exact (omega_not_inCone_child_parent axis v c hp).elim
      | inr he =>
          exact (omega_children_label_injective axis v he).symm
  | cons t w ih =>
      have hs := omega_inCone_step_back_or_root axis
        (omegaStep axis v c)
        (omegaDescend axis (omegaStep axis v d) w) t h
      cases hs with
      | inl hp =>
          exact ih hp
      | inr he =>
          have hp := congrArg (omegaParent axis) he
          rw [omegaParent_step, omegaParent_step] at hp
          have hv : OmegaInCone axis (omegaStep axis v d) v := ⟨w, hp⟩
          exact (omega_not_inCone_child_parent axis v d hv).elim

/-- Distinct child directions define disjoint descendant cones. -/
theorem omega_distinct_child_cones (axis : TreeN) (v : OmegaNode axis)
    (c d : TreeN) (hcd : c ≠ d) (x : OmegaNode axis) :
    ¬ (OmegaInCone axis (omegaStep axis v c) x ∧
       OmegaInCone axis (omegaStep axis v d) x) := by
  intro hx
  obtain ⟨hc, hd⟩ := hx
  obtain ⟨w, hw⟩ := hd
  have htag : c = d := omega_child_cone_tag axis v c d w (by
    rw [hw]
    exact hc)
  exact hcd htag

/-- After its first edge, a forward ray stays in the corresponding
    primitive child cone at every positive index. -/
theorem omegaRayVertex_first_cone (axis : TreeN)
    (base : OmegaNode axis) (r : RayOmega) (n : TreeN) :
    OmegaInCone axis (omegaStep axis base (r TreeN.zero))
      (omegaRayVertex axis base r (TreeN.succ n)) := by
  induction n with
  | nil =>
      exact ⟨[], rfl⟩
  | cons t n ih =>
      rw [omegaRayVertex_succ]
      exact omega_inCone_step axis
        (omegaStep axis base (r TreeN.zero))
        (omegaRayVertex axis base r (TreeN.succ n))
        (r (TreeN.succ n)) ih

/-- Two rays from the same vertex which choose different first labels never
    share a vertex after their first edges, even at different indices. -/
theorem omegaRayVertex_first_split_no_meet (axis : TreeN)
    (base : OmegaNode axis) (r s : RayOmega)
    (h : r TreeN.zero ≠ s TreeN.zero) (m n : TreeN) :
    omegaRayVertex axis base r (TreeN.succ m) ≠
      omegaRayVertex axis base s (TreeN.succ n) := by
  intro he
  have hr := omegaRayVertex_first_cone axis base r m
  have hs := omegaRayVertex_first_cone axis base s n
  apply omega_distinct_child_cones axis base
    (r TreeN.zero) (s TreeN.zero) h
    (omegaRayVertex axis base r (TreeN.succ m))
  constructor
  · exact hr
  · rw [he]
    exact hs

end Rootless
end LocalStar

