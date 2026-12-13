import Rootless_Ends.H0CommonPast
import TreeFoundation.InfiniteRays

namespace LocalStar
namespace Rootless

/-- The actual global primitive vertices visited by a labelled forward ray. -/
def omegaRayVertex (axis : TreeN) (base : OmegaNode axis)
    (r : RayOmega) (n : TreeN) : OmegaNode axis :=
  omegaDescend axis base (Ray.prefixAt r n)

theorem omegaRayVertex_zero (axis : TreeN) (base : OmegaNode axis)
    (r : RayOmega) :
    omegaRayVertex axis base r TreeN.zero = base := by
  rfl

theorem omegaRayVertex_succ (axis : TreeN) (base : OmegaNode axis)
    (r : RayOmega) (n : TreeN) :
    omegaRayVertex axis base r (TreeN.succ n) =
      omegaStep axis (omegaRayVertex axis base r n) (r n) := by
  rfl

theorem omegaRayVertex_parent_succ (axis : TreeN) (base : OmegaNode axis)
    (r : RayOmega) (n : TreeN) :
    omegaParent axis (omegaRayVertex axis base r (TreeN.succ n)) =
      omegaRayVertex axis base r n := by
  rw [omegaRayVertex_succ, omegaParent_step]

theorem omegaRayVertex_incoming_succ (axis : TreeN) (base : OmegaNode axis)
    (r : RayOmega) (n : TreeN) :
    omegaIncoming axis (omegaRayVertex axis base r (TreeN.succ n)) = r n := by
  rw [omegaRayVertex_succ, omegaIncoming_step]

theorem omegaRayVertex_labels_unique (axis : TreeN) (base : OmegaNode axis)
    (r s : RayOmega)
    (h : ∀ n : TreeN, omegaRayVertex axis base r n = omegaRayVertex axis base s n) :
    r = s := by
  funext n
  calc
    r n = omegaIncoming axis (omegaRayVertex axis base r (TreeN.succ n)) :=
      (omegaRayVertex_incoming_succ axis base r n).symm
    _ = omegaIncoming axis (omegaRayVertex axis base s (TreeN.succ n)) :=
      congrArg (omegaIncoming axis) (h (TreeN.succ n))
    _ = s n := omegaRayVertex_incoming_succ axis base s n

/-- All finitely many ray edges lie together in a finite-arity stage. -/
def omegaRayEdges (base : OmegaNode TreeN.zero)
    (r : RayOmega) : TreeN → List (OmegaNode TreeN.zero × TreeN)
  | [] => []
  | _ :: n => (omegaRayVertex TreeN.zero base r n, r n) :: omegaRayEdges base r n

theorem omegaRayEdges_stage (base : OmegaNode TreeN.zero)
    (r : RayOmega) (n : TreeN) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∀ e : OmegaNode TreeN.zero × TreeN,
        ListOps.InL e (omegaRayEdges base r n) →
          ∃ u : Node b (zeroAxis hb), ∃ d : Child b,
            omegaNode (zeroAxis hb) u = e.1 ∧ d.idx = e.2 ∧
            omegaNode (zeroAxis hb) (step (zeroAxis hb) u d) =
              omegaStep TreeN.zero e.1 e.2 := by
  obtain ⟨b, hb, _, he⟩ :=
    omega_finite_subgraph_stage [] (omegaRayEdges base r n)
  exact ⟨b, hb, he⟩

/-- The unbounded-label ray, as actual primitive vertices, is not any embedded
    fixed-finite-arity ray starting at the same global vertex. -/
theorem omegaIdentityRay_not_finite (axis : TreeN) (base : OmegaNode axis)
    (b : TreeN) (r : RayFinite b) :
    ¬ ∀ n : TreeN,
      omegaRayVertex axis base (RayOmega.ofFinite r) n =
        omegaRayVertex axis base RayOmega.identityRay n := by
  intro h
  have he : ∀ n : TreeN,
      RayOmega.ofFinite r n = RayOmega.identityRay n := by
    intro n
    calc
      RayOmega.ofFinite r n =
          omegaIncoming axis
            (omegaRayVertex axis base (RayOmega.ofFinite r) (TreeN.succ n)) :=
        (omegaRayVertex_incoming_succ axis base (RayOmega.ofFinite r) n).symm
      _ = omegaIncoming axis
            (omegaRayVertex axis base RayOmega.identityRay (TreeN.succ n)) :=
        congrArg (omegaIncoming axis) (h (TreeN.succ n))
      _ = RayOmega.identityRay n :=
        omegaRayVertex_incoming_succ axis base RayOmega.identityRay n
  exact RayOmega.identityRay_not_finite b r he

end Rootless
end LocalStar

