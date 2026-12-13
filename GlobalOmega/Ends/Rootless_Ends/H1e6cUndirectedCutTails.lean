import Rootless_Ends.H1e6bUndirectedRayTailRepresentation

namespace LocalStar
namespace Rootless

theorem omegaUndirectedRay_forward_cut_avoids {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN)
    (hforward : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n)
    (removed : List (OmegaNode axis)) (k : TreeN) :
    ¬ ListOps.InL
      (r.vertex (n + (omegaFiniteCutBound
        (omegaUndirectedRay_forwardAsRay r n) removed + k))) removed := by
  have hv := omegaUndirectedRay_forward_vertices r n hforward
    (omegaFiniteCutBound (omegaUndirectedRay_forwardAsRay r n) removed + k)
  rw [← hv]
  exact omegaForwardRay_tail_avoids
    (omegaUndirectedRay_forwardAsRay r n) removed k

theorem omegaUndirectedRay_forward_cut_connected {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN)
    (hforward : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n)
    (removed : List (OmegaNode axis)) (k l : TreeN) :
    OmegaFiniteCutReach axis removed
      (r.vertex (n + (omegaFiniteCutBound
        (omegaUndirectedRay_forwardAsRay r n) removed + k)))
      (r.vertex (n + (omegaFiniteCutBound
        (omegaUndirectedRay_forwardAsRay r n) removed + l))) := by
  have hk := omegaUndirectedRay_forward_vertices r n hforward
    (omegaFiniteCutBound (omegaUndirectedRay_forwardAsRay r n) removed + k)
  have hl := omegaUndirectedRay_forward_vertices r n hforward
    (omegaFiniteCutBound (omegaUndirectedRay_forwardAsRay r n) removed + l)
  simpa only [hk, hl] using
    (omegaForwardRay_tails_connected
      (omegaUndirectedRay_forwardAsRay r n) removed k l)

theorem omegaUndirectedRay_backward_cut_avoids {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis)
    (hback : ∀ n : TreeN,
      ¬ omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n)
    (removed : List (OmegaNode axis)) (k : TreeN) :
    ¬ ListOps.InL
      (r.vertex
        (omegaBackwardFiniteCutBound axis (r.vertex TreeN.zero) removed + k))
      removed := by
  have hv := omegaUndirectedRay_backward_vertices r hback
    (omegaBackwardFiniteCutBound axis (r.vertex TreeN.zero) removed + k)
  rw [hv]
  exact omegaBackwardRay_tail_avoids axis (r.vertex TreeN.zero) removed k

theorem omegaUndirectedRay_backward_cut_connected {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis)
    (hback : ∀ n : TreeN,
      ¬ omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n)
    (removed : List (OmegaNode axis)) (k l : TreeN) :
    OmegaFiniteCutReach axis removed
      (r.vertex
        (omegaBackwardFiniteCutBound axis (r.vertex TreeN.zero) removed + k))
      (r.vertex
        (omegaBackwardFiniteCutBound axis (r.vertex TreeN.zero) removed + l)) := by
  have hk := omegaUndirectedRay_backward_vertices r hback
    (omegaBackwardFiniteCutBound axis (r.vertex TreeN.zero) removed + k)
  have hl := omegaUndirectedRay_backward_vertices r hback
    (omegaBackwardFiniteCutBound axis (r.vertex TreeN.zero) removed + l)
  simpa only [hk, hl] using
    (omegaBackwardRay_tails_connected axis (r.vertex TreeN.zero) removed k l)

theorem omegaUndirectedRay_forward_end_independent {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n m : TreeN)
    (hn : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n)
    (hm : omegaParent axis (r.vertex (TreeN.succ m)) = r.vertex m) :
    omegaForwardEndOf (omegaUndirectedRay_forwardAsRay r n) =
      omegaForwardEndOf (omegaUndirectedRay_forwardAsRay r m) := by
  apply (omegaForwardEnd_eq_iff
    (omegaUndirectedRay_forwardAsRay r n)
    (omegaUndirectedRay_forwardAsRay r m)).mpr
  refine ⟨m, n, ?_⟩
  intro k
  calc
    omegaForwardVertex (omegaUndirectedRay_forwardAsRay r n) (m + k) =
        r.vertex (n + (m + k)) :=
      omegaUndirectedRay_forward_vertices r n hn (m + k)
    _ = r.vertex (m + (n + k)) :=
      congrArg r.vertex (TreeN.add_left_comm n m k)
    _ = omegaForwardVertex (omegaUndirectedRay_forwardAsRay r m) (n + k) :=
      (omegaUndirectedRay_forward_vertices r m hm (n + k)).symm

theorem omegaUndirectedRay_backward_forward_cut_separate
    (r s : OmegaUndirectedSimpleRay TreeN.zero) (n : TreeN)
    (hback : ∀ k : TreeN,
      ¬ omegaParent TreeN.zero (r.vertex (TreeN.succ k)) = r.vertex k)
    (hforward : omegaParent TreeN.zero (s.vertex (TreeN.succ n)) = s.vertex n) :
    ¬ ∀ removed : List (OmegaNode TreeN.zero),
      OmegaFiniteCutReach TreeN.zero removed
        (r.vertex
          (omegaBackwardFiniteCutBound TreeN.zero (r.vertex TreeN.zero) removed))
        (s.vertex (n + omegaFiniteCutBound
          (omegaUndirectedRay_forwardAsRay s n) removed)) := by
  intro hcut
  have h : OmegaBackwardForwardCutEq TreeN.zero (r.vertex TreeN.zero)
      (omegaUndirectedRay_forwardAsRay s n) := by
    intro removed
    have hr := omegaUndirectedRay_backward_vertices r hback
      (omegaBackwardFiniteCutBound TreeN.zero (r.vertex TreeN.zero) removed)
    have hs := omegaUndirectedRay_forward_vertices s n hforward
      (omegaFiniteCutBound (omegaUndirectedRay_forwardAsRay s n) removed)
    simpa only [hr, hs] using hcut removed
  exact omegaBackwardForwardCutEq_impossible (r.vertex TreeN.zero)
    (omegaUndirectedRay_forwardAsRay s n) h

end Rootless
end LocalStar

