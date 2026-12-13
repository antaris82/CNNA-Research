import Rootless_Global.G69SplitGeometry
import Rootless_Ends.H1cForwardSeparation

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaDescend_avoid_edge_outside_cone
    (root x cut : OmegaNode TreeN.zero) (d : TreeN)
    (hx : OmegaInCone TreeN.zero root x)
    (hcut : ¬ OmegaInCone TreeN.zero root cut) :
    ∀ w : Word TreeN,
      OmegaAvoidReach TreeN.zero cut d x (omegaDescend TreeN.zero x w) := by
  intro w
  induction w with
  | nil => exact OmegaAvoidReach.refl x
  | cons c w ih =>
      have hc : OmegaInCone TreeN.zero root (omegaDescend TreeN.zero x w) :=
        omegaConfluentCone_trans root x (omegaDescend TreeN.zero x w) hx ⟨w, rfl⟩
      have hn : omegaDescend TreeN.zero x w ≠ cut := by
        intro h
        apply hcut
        rw [← h]
        exact hc
      change OmegaAvoidReach TreeN.zero cut d x
        (omegaStep TreeN.zero (omegaDescend TreeN.zero x w) c)
      exact OmegaAvoidReach.trans ih
        (OmegaAvoidReach.forward (omegaDescend TreeN.zero x w) c (Or.inl hn))

theorem omegaPairHull_child_branch_location
    (v x : OmegaNode TreeN.zero) (c : TreeN)
    (hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaComputedPairHullEdges v x)) :
    e = (v, c) ∨ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) e.1 := by
  obtain ⟨p, d⟩ := e
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  by_cases h : (p, d) = (v, c)
  · exact Or.inl h
  · right
    letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) p) :=
      omegaConeDecidable (omegaStep TreeN.zero v c) p
    by_cases hp : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) p
    · exact hp
    · have hav : OmegaAvoidReach TreeN.zero p d v (omegaStep TreeN.zero v c) := by
        apply OmegaAvoidReach.forward
        by_cases hv : v = p
        · right
          intro hcd
          apply h
          subst p
          subst d
          rfl
        · exact Or.inl hv
      obtain ⟨w, hw⟩ := hx
      have htail : OmegaAvoidReach TreeN.zero p d (omegaStep TreeN.zero v c) x := by
        rw [← hw]
        exact omegaDescend_avoid_edge_outside_cone
          (omegaStep TreeN.zero v c) (omegaStep TreeN.zero v c) p d
          ⟨[], rfl⟩ hp w
      have hi := omega_inCone_avoid_iff TreeN.zero p d (OmegaAvoidReach.trans hav htail)
      have hs := (omegaComputedPairHullEdges_mem_iff v x (p, d)).mp he
      cases hs with
      | inl hs => exact (hs.1 (hi.mpr hs.2)).elim
      | inr hs => exact (hs.2 (hi.mp hs.1)).elim

theorem omegaPairHull_distinct_child_branches_disjoint
    (v x y : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d)
    (hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x)
    (hy : OmegaInCone TreeN.zero (omegaStep TreeN.zero v d) y)
    (e : OmegaOrientedEdge TreeN.zero)
    (hex : InL e (omegaComputedPairHullEdges v x))
    (hey : InL e (omegaComputedPairHullEdges v y)) : False := by
  have hc := omegaPairHull_child_branch_location v x c hx e hex
  have hd := omegaPairHull_child_branch_location v y d hy e hey
  cases hc with
  | inl hc =>
      cases hd with
      | inl hd => exact hcd (congrArg Prod.snd (hc.symm.trans hd))
      | inr hd =>
          rw [hc] at hd
          exact omega_not_inCone_child_parent TreeN.zero v d hd
  | inr hc =>
      cases hd with
      | inl hd =>
          rw [hd] at hc
          exact omega_not_inCone_child_parent TreeN.zero v c hc
      | inr hd =>
          exact omega_distinct_child_cones TreeN.zero v c d hcd e.1 ⟨hc, hd⟩

theorem omegaComputedHull_distinct_child_cones_disjoint
    (v : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d)
    (xs ys : List (OmegaNode TreeN.zero))
    (hx : ∀ x, InL x xs → OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x)
    (hy : ∀ y, InL y ys → OmegaInCone TreeN.zero (omegaStep TreeN.zero v d) y)
    (e : OmegaOrientedEdge TreeN.zero)
    (hex : InL e (omegaComputedTerminalHullEdges v xs))
    (hey : InL e (omegaComputedTerminalHullEdges v ys)) : False := by
  obtain ⟨x, hxs, hex⟩ := (omegaComputedTerminalHullEdges_mem_iff_anchor v xs e).mp hex
  obtain ⟨y, hys, hey⟩ := (omegaComputedTerminalHullEdges_mem_iff_anchor v ys e).mp hey
  exact omegaPairHull_distinct_child_branches_disjoint v x y c d hcd
    (hx x hxs) (hy y hys) e
    ((omegaComputedPairHullEdges_mem_iff v x e).mpr hex)
    ((omegaComputedPairHullEdges_mem_iff v y e).mpr hey)

end Rootless
end LocalStar
