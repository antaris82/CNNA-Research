import Rootless_Ends.H1e6aUndirectedRayDirection

namespace LocalStar
namespace Rootless

def omegaUndirectedRay_forwardLabels {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN) : RayOmega :=
  fun k => omegaIncoming axis (r.vertex (TreeN.succ (n + k)))

def omegaUndirectedRay_forwardAsRay {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN) : OmegaForwardRay axis :=
  ⟨r.vertex n, omegaUndirectedRay_forwardLabels r n⟩

theorem omegaUndirectedRay_forward_step {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN)
    (hforward : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n)
    (k : TreeN) :
    r.vertex (TreeN.succ (n + k)) =
      omegaStep axis (r.vertex (n + k))
        (omegaUndirectedRay_forwardLabels r n k) := by
  have hf := omegaUndirectedRay_forward_tail r n hforward k
  change r.vertex (TreeN.succ (n + k)) =
    omegaStep axis (r.vertex (n + k))
      (omegaIncoming axis (r.vertex (TreeN.succ (n + k))))
  calc
    r.vertex (TreeN.succ (n + k)) =
        omegaStep axis
          (omegaParent axis (r.vertex (TreeN.succ (n + k))))
          (omegaIncoming axis (r.vertex (TreeN.succ (n + k)))) :=
      (omegaStep_parent axis _).symm
    _ = omegaStep axis (r.vertex (n + k))
          (omegaIncoming axis (r.vertex (TreeN.succ (n + k)))) :=
      congrArg
        (fun w : OmegaNode axis =>
          omegaStep axis w
            (omegaIncoming axis (r.vertex (TreeN.succ (n + k))))) hf

theorem omegaUndirectedRay_forward_vertices {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN)
    (hforward : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n) :
    ∀ k : TreeN,
      omegaForwardVertex (omegaUndirectedRay_forwardAsRay r n) k =
        r.vertex (n + k) := by
  intro k
  induction k with
  | nil =>
      change r.vertex n = r.vertex (n + TreeN.zero)
      exact congrArg r.vertex (TreeN.add_zero n).symm
  | cons c k ih =>
      cases c
      have iheq : omegaRayVertex axis (r.vertex n)
          (omegaUndirectedRay_forwardLabels r n) k = r.vertex (n + k) := ih
      change omegaRayVertex axis (r.vertex n) (omegaUndirectedRay_forwardLabels r n)
        (TreeN.succ k) = r.vertex (n + TreeN.succ k)
      calc
        omegaRayVertex axis (r.vertex n) (omegaUndirectedRay_forwardLabels r n)
            (TreeN.succ k) =
          omegaStep axis
            (omegaRayVertex axis (r.vertex n) (omegaUndirectedRay_forwardLabels r n) k)
            (omegaUndirectedRay_forwardLabels r n k) :=
          omegaRayVertex_succ axis _ _ k
        _ = omegaStep axis (r.vertex (n + k))
              (omegaUndirectedRay_forwardLabels r n k) :=
          congrArg (fun w : OmegaNode axis =>
            omegaStep axis w (omegaUndirectedRay_forwardLabels r n k)) iheq
        _ = r.vertex (TreeN.succ (n + k)) :=
          (omegaUndirectedRay_forward_step r n hforward k).symm
        _ = r.vertex (n + TreeN.succ k) :=
          congrArg r.vertex (TreeN.add_succ n k).symm

theorem omegaUndirectedRay_forward_representation {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN)
    (hforward : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n) :
    ∃ x : OmegaForwardRay axis,
      x.origin = r.vertex n ∧
        ∀ k : TreeN, omegaForwardVertex x k = r.vertex (n + k) := by
  refine ⟨omegaUndirectedRay_forwardAsRay r n, rfl, ?_⟩
  exact omegaUndirectedRay_forward_vertices r n hforward

theorem omegaUndirectedRay_forward_labels_unique {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN)
    (hforward : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n)
    (s : RayOmega)
    (hv : ∀ k : TreeN,
      omegaRayVertex axis (r.vertex n) s k = r.vertex (n + k)) :
    s = omegaUndirectedRay_forwardLabels r n := by
  apply omegaRayVertex_labels_unique axis (r.vertex n) s
    (omegaUndirectedRay_forwardLabels r n)
  intro k
  calc
    omegaRayVertex axis (r.vertex n) s k = r.vertex (n + k) := hv k
    _ = omegaRayVertex axis (r.vertex n)
        (omegaUndirectedRay_forwardLabels r n) k :=
      (omegaUndirectedRay_forward_vertices r n hforward k).symm

theorem omegaUndirectedRay_backward_vertices {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis)
    (h : ∀ n : TreeN,
      ¬ omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n) :
    ∀ k : TreeN,
      r.vertex k = omegaParentIter axis (r.vertex TreeN.zero) k := by
  intro k
  induction k with
  | nil => rfl
  | cons c k ih =>
      cases c
      calc
        r.vertex (TreeN.succ k) = omegaParent axis (r.vertex k) :=
          (omegaUndirectedRay_backward_of_no_forward r h k).symm
        _ = omegaParent axis (omegaParentIter axis (r.vertex TreeN.zero) k) :=
          congrArg (omegaParent axis) ih
        _ = omegaParentIter axis (r.vertex TreeN.zero) (TreeN.succ k) :=
          (omegaParentIter_succ axis (r.vertex TreeN.zero) k).symm

end Rootless
end LocalStar

