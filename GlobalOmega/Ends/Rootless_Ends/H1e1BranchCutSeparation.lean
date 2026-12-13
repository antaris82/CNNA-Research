import Rootless_Ends.H1e0FiniteCutReach

namespace LocalStar
namespace Rootless

theorem omegaFiniteCutReach_to_edgeAvoid (axis : TreeN)
    (removed : List (OmegaNode axis)) (cut : OmegaNode axis)
    (cutDir : TreeN) (hcut : ListOps.InL cut removed)
    {u v : OmegaNode axis}
    (h : OmegaFiniteCutReach axis removed u v) :
    OmegaAvoidReach axis cut cutDir u v := by
  induction h with
  | refl w hw =>
      exact OmegaAvoidReach.refl w
  | forward w d hw hwd =>
      apply OmegaAvoidReach.forward w d
      left
      intro he
      apply hw
      rw [he]
      exact hcut
  | reverse h ih =>
      exact OmegaAvoidReach.reverse ih
  | trans h₁ h₂ ih₁ ih₂ =>
      exact OmegaAvoidReach.trans ih₁ ih₂

theorem omegaFiniteCutReach_childCone_iff (axis : TreeN)
    (removed : List (OmegaNode axis)) (cut : OmegaNode axis)
    (cutDir : TreeN) (hcut : ListOps.InL cut removed)
    {u v : OmegaNode axis}
    (h : OmegaFiniteCutReach axis removed u v) :
    OmegaInCone axis (omegaStep axis cut cutDir) u ↔
      OmegaInCone axis (omegaStep axis cut cutDir) v := by
  exact omega_inCone_avoid_iff axis cut cutDir
    (omegaFiniteCutReach_to_edgeAvoid axis removed cut cutDir hcut h)

theorem omegaFiniteCutReach_distinct_child_cones (axis : TreeN)
    (cut : OmegaNode axis) (c d : TreeN) (hcd : c ≠ d)
    (removed : List (OmegaNode axis)) (hcut : ListOps.InL cut removed)
    {u v : OmegaNode axis}
    (hu : OmegaInCone axis (omegaStep axis cut c) u)
    (hv : OmegaInCone axis (omegaStep axis cut d) v) :
    ¬ OmegaFiniteCutReach axis removed u v := by
  intro hreach
  have hv' : OmegaInCone axis (omegaStep axis cut c) v :=
    (omegaFiniteCutReach_childCone_iff axis removed cut c hcut hreach).mp hu
  exact omega_distinct_child_cones axis cut c d hcd v ⟨hv', hv⟩

theorem omegaFiniteCutReach_first_split_singleton (axis : TreeN)
    (base : OmegaNode axis) (r s : RayOmega)
    (h : r TreeN.zero ≠ s TreeN.zero) (m n : TreeN) :
    ¬ OmegaFiniteCutReach axis [base]
      (omegaRayVertex axis base r (TreeN.succ m))
      (omegaRayVertex axis base s (TreeN.succ n)) := by
  exact omegaFiniteCutReach_distinct_child_cones axis base
    (r TreeN.zero) (s TreeN.zero) h [base] (Or.inl rfl)
    (omegaRayVertex_first_cone axis base r m)
    (omegaRayVertex_first_cone axis base s n)

end Rootless
end LocalStar

