import Rootless_Ends.H1ForwardRays

namespace LocalStar
namespace Rootless

/-- Iterating the already-defined primitive parent map. -/
def omegaParentIter (axis : TreeN) (v : OmegaNode axis) : TreeN → OmegaNode axis
  | [] => v
  | _ :: n => omegaParent axis (omegaParentIter axis v n)

theorem omegaParentIter_zero (axis : TreeN) (v : OmegaNode axis) :
    omegaParentIter axis v TreeN.zero = v := by
  rfl

theorem omegaParentIter_succ (axis : TreeN) (v : OmegaNode axis)
    (n : TreeN) :
    omegaParentIter axis v (TreeN.succ n) =
      omegaParent axis (omegaParentIter axis v n) := by
  rfl

theorem omegaParentIter_step (axis : TreeN) (v : OmegaNode axis)
    (c : TreeN) (n : TreeN) :
    omegaParentIter axis (omegaStep axis v c) (TreeN.succ n) =
      omegaParentIter axis v n := by
  induction n with
  | nil =>
      change omegaParent axis (omegaStep axis v c) = v
      exact omegaParent_step axis v c
  | cons d n ih =>
      cases d
      change omegaParent axis
          (omegaParentIter axis (omegaStep axis v c) (TreeN.succ n)) =
        omegaParent axis (omegaParentIter axis v n)
      rw [ih]

theorem omegaParentIter_descend (axis : TreeN) (root : OmegaNode axis)
    (w : Word TreeN) :
    omegaParentIter axis (omegaDescend axis root w) (Word.depth w) = root := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change omegaParentIter axis
          (omegaStep axis (omegaDescend axis root w) c)
          (TreeN.succ (Word.depth w)) = root
      rw [omegaParentIter_step]
      exact ih

theorem omegaParentIter_from_cone (axis : TreeN)
    (root v : OmegaNode axis) (h : OmegaInCone axis root v) :
    ∃ n : TreeN, omegaParentIter axis v n = root := by
  obtain ⟨w, hw⟩ := h
  refine ⟨Word.depth w, ?_⟩
  rw [← hw]
  exact omegaParentIter_descend axis root w

theorem omegaParentIter_nonstationary (axis : TreeN)
    (v : OmegaNode axis) (n : TreeN) :
    omegaParentIter axis v (TreeN.succ n) ≠ omegaParentIter axis v n := by
  rw [omegaParentIter_succ]
  exact omega_parent_ne_self axis (omegaParentIter axis v n)

/-- Backward chains from any two vertices meet, with possibly different offsets. -/
theorem omega_backward_chains_meet
    (u v : OmegaNode TreeN.zero) :
    ∃ m n : TreeN,
      omegaParentIter TreeN.zero u m = omegaParentIter TreeN.zero v n := by
  obtain ⟨a, hau, hav⟩ := omega_shared_past u v
  obtain ⟨m, hm⟩ := omegaParentIter_from_cone TreeN.zero a u hau
  obtain ⟨n, hn⟩ := omegaParentIter_from_cone TreeN.zero a v hav
  exact ⟨m, n, hm.trans hn.symm⟩

/-- Once the backward trajectories meet, their further tails agree pointwise. -/
theorem omega_backward_chains_common_tail
    (u v : OmegaNode TreeN.zero) :
    ∃ m n : TreeN, ∀ k : TreeN,
      omegaParentIter TreeN.zero (omegaParentIter TreeN.zero u m) k =
        omegaParentIter TreeN.zero (omegaParentIter TreeN.zero v n) k := by
  obtain ⟨m, n, h⟩ := omega_backward_chains_meet u v
  exact ⟨m, n, fun k =>
    congrArg (fun x => omegaParentIter TreeN.zero x k) h⟩

end Rootless
end LocalStar

