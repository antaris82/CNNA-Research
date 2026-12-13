import Rootless_Global.G75HullBranchSeparation

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaPairHull_outside_child_branch
    (v x : OmegaNode TreeN.zero) (c : TreeN)
    (hx : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaComputedPairHullEdges v x)) :
    e ≠ (v, c) ∧
      ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) e.1 := by
  constructor
  · intro h
    subst e
    have hs := (omegaComputedPairHullEdges_mem_iff v x (v, c)).mp he
    have hv := omega_not_inCone_child_parent TreeN.zero v c
    cases hs with
    | inl hs => exact hx hs.2
    | inr hs => exact hv hs.1
  · intro hp
    obtain ⟨p, d⟩ := e
    have hstep : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c)
        (omegaStep TreeN.zero p d) :=
      omegaConfluentCone_trans (omegaStep TreeN.zero v c) p
        (omegaStep TreeN.zero p d) hp ⟨[d], rfl⟩
    have hv : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero p d) v := by
      intro h
      apply omega_not_inCone_child_parent TreeN.zero v c
      exact omegaConfluentCone_trans (omegaStep TreeN.zero v c)
        (omegaStep TreeN.zero p d) v hstep h
    have hxo : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero p d) x := by
      intro h
      apply hx
      exact omegaConfluentCone_trans (omegaStep TreeN.zero v c)
        (omegaStep TreeN.zero p d) x hstep h
    have hs := (omegaComputedPairHullEdges_mem_iff v x (p, d)).mp he
    cases hs with
    | inl hs => exact hxo hs.2
    | inr hs => exact hv hs.1

theorem omegaPairHull_child_outside_disjoint
    (v x y : OmegaNode TreeN.zero) (c : TreeN)
    (hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x)
    (hy : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) y)
    (e : OmegaOrientedEdge TreeN.zero)
    (hex : InL e (omegaComputedPairHullEdges v x))
    (hey : InL e (omegaComputedPairHullEdges v y)) : False := by
  have hi := omegaPairHull_child_branch_location v x c hx e hex
  have ho := omegaPairHull_outside_child_branch v y c hy e hey
  cases hi with
  | inl hi => exact ho.1 hi
  | inr hi => exact ho.2 hi

theorem omegaComputedHull_child_outside_disjoint
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (xs ys : List (OmegaNode TreeN.zero))
    (hx : ∀ x, InL x xs → OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x)
    (hy : ∀ y, InL y ys → ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) y)
    (e : OmegaOrientedEdge TreeN.zero)
    (hex : InL e (omegaComputedTerminalHullEdges v xs))
    (hey : InL e (omegaComputedTerminalHullEdges v ys)) : False := by
  obtain ⟨x, hxs, hxe⟩ := (omegaComputedTerminalHullEdges_mem_iff_anchor v xs e).mp hex
  obtain ⟨y, hys, hye⟩ := (omegaComputedTerminalHullEdges_mem_iff_anchor v ys e).mp hey
  exact omegaPairHull_child_outside_disjoint v x y c (hx x hxs) (hy y hys) e
    ((omegaComputedPairHullEdges_mem_iff v x e).mpr hxe)
    ((omegaComputedPairHullEdges_mem_iff v y e).mpr hye)

end Rootless
end LocalStar
