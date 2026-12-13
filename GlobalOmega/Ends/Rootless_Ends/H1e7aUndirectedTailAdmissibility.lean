import Rootless_Ends.H1e6cUndirectedCutTails

namespace LocalStar
namespace Rootless

def OmegaUndirectedTailAdmissible {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) : Prop :=
  ∀ removed : List (OmegaNode axis),
    ∃ bound : TreeN,
      (∀ k : TreeN,
        ¬ ListOps.InL (r.vertex (bound + k)) removed) ∧
      (∀ k l : TreeN,
        OmegaFiniteCutReach axis removed
          (r.vertex (bound + k)) (r.vertex (bound + l)))

theorem omegaUndirectedRay_forward_admissible {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN)
    (hforward : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n) :
    OmegaUndirectedTailAdmissible r := by
  intro removed
  let bound := omegaFiniteCutBound (omegaUndirectedRay_forwardAsRay r n) removed
  refine ⟨n + bound, ?_, ?_⟩
  · intro k
    have hk : ¬ ListOps.InL (r.vertex (n + (bound + k))) removed :=
      omegaUndirectedRay_forward_cut_avoids r n hforward removed k
    have hidx : (n + bound) + k = n + (bound + k) :=
      TreeN.add_assoc n bound k
    exact hidx.symm ▸ hk
  · intro k l
    have hkl : OmegaFiniteCutReach axis removed
        (r.vertex (n + (bound + k)))
        (r.vertex (n + (bound + l))) :=
      omegaUndirectedRay_forward_cut_connected r n hforward removed k l
    have hk : (n + bound) + k = n + (bound + k) :=
      TreeN.add_assoc n bound k
    have hl : (n + bound) + l = n + (bound + l) :=
      TreeN.add_assoc n bound l
    exact hk.symm ▸ hl.symm ▸ hkl

theorem omegaUndirectedRay_backward_admissible {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis)
    (hback : ∀ n : TreeN,
      ¬ omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n) :
    OmegaUndirectedTailAdmissible r := by
  intro removed
  refine ⟨omegaBackwardFiniteCutBound axis (r.vertex TreeN.zero) removed,
    ?_, ?_⟩
  · intro k
    exact omegaUndirectedRay_backward_cut_avoids r hback removed k
  · intro k l
    exact omegaUndirectedRay_backward_cut_connected r hback removed k l

theorem omegaUndirectedRay_admissible_of_orientation {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis)
    (h : (∃ n : TreeN,
      omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n) ∨
      (∀ n : TreeN,
        ¬ omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n)) :
    OmegaUndirectedTailAdmissible r := by
  cases h with
  | inl hf =>
      obtain ⟨n, hn⟩ := hf
      exact omegaUndirectedRay_forward_admissible r n hn
  | inr hb =>
      exact omegaUndirectedRay_backward_admissible r hb

theorem omegaUndirectedRay_admissible_not_not {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) :
    ¬¬ OmegaUndirectedTailAdmissible r := by
  intro hnot
  have hback : ∀ n : TreeN,
      ¬ omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n := by
    intro n hf
    exact hnot (omegaUndirectedRay_forward_admissible r n hf)
  exact hnot (omegaUndirectedRay_backward_admissible r hback)

end Rootless
end LocalStar

