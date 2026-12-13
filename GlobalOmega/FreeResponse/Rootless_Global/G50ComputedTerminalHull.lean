import Rootless_Global.G49FiniteCutQuadraticEnergy
import Rootless_Global.G45ComputedConfluentGeodesic
import Rootless_Global.G38ConfluentExactSeparation

open ListOps

namespace LocalStar
namespace Rootless

def omegaComputedPairHullEdges (u v : OmegaNode TreeN.zero) :
    List (OmegaOrientedEdge TreeN.zero) :=
  let p := omegaComputedConfluentPath u v
  appL (omegaUpEdges u p.leftLength) (omegaUpEdges v p.rightLength)

theorem omegaComputedPairHullEdges_mem_iff
    (u v : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedPairHullEdges u v) ↔
      omegaEdgeSeparatesTerminals e.1 e.2 u v := by
  exact omegaConfluentPath_edge_iff_separating u v
    (omegaComputedConfluentPath u v) e

def omegaComputedAnchorHullRaw (anchor : OmegaNode TreeN.zero) :
    List (OmegaNode TreeN.zero) → List (OmegaOrientedEdge TreeN.zero)
  | [] => []
  | v :: vs =>
      appL (omegaComputedPairHullEdges anchor v)
        (omegaComputedAnchorHullRaw anchor vs)

theorem omegaComputedAnchorHullRaw_mem_iff
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedAnchorHullRaw anchor vs) ↔
      ∃ v, InL v vs ∧ omegaEdgeSeparatesTerminals e.1 e.2 anchor v := by
  induction vs with
  | nil =>
      constructor
      · intro h
        exact h.elim
      · intro h
        obtain ⟨v, hv, _⟩ := h
        exact hv.elim
  | cons v vs ih =>
      constructor
      · intro h
        have hh : InL e (omegaComputedPairHullEdges anchor v) ∨
            InL e (omegaComputedAnchorHullRaw anchor vs) := by
          exact inL_appL_cases _ _ h
        cases hh with
        | inl he =>
            exact ⟨v, Or.inl rfl,
              (omegaComputedPairHullEdges_mem_iff anchor v e).mp he⟩
        | inr he =>
            obtain ⟨w, hw, hs⟩ := ih.mp he
            exact ⟨w, Or.inr hw, hs⟩
      · intro h
        obtain ⟨w, hw, hs⟩ := h
        cases hw with
        | inl he =>
            subst w
            exact inL_appL_left _
              ((omegaComputedPairHullEdges_mem_iff anchor v e).mpr hs)
        | inr hw =>
            exact inL_appL_right _ (ih.mpr ⟨w, hw, hs⟩)

def omegaComputedTerminalHullEdges (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) :
    List (OmegaOrientedEdge TreeN.zero) :=
  FTree.dedupL (omegaComputedAnchorHullRaw anchor vs)

theorem omegaComputedTerminalHullEdges_nodup
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) :
    NodupL (omegaComputedTerminalHullEdges anchor vs) := by
  exact FTree.nodup_dedupL _

theorem omegaComputedTerminalHullEdges_mem_iff_anchor
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      ∃ v, InL v vs ∧ omegaEdgeSeparatesTerminals e.1 e.2 anchor v := by
  exact (FTree.mem_dedupL (omegaComputedAnchorHullRaw anchor vs) e).trans
    (omegaComputedAnchorHullRaw_mem_iff anchor vs e)

theorem omegaComputedTerminalHullEdges_mem_iff
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      ∃ u, InL u vs ∧ ∃ v, InL v vs ∧
        omegaEdgeSeparatesTerminals e.1 e.2 u v := by
  exact (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).trans
    (omega_terminal_separation_iff_anchor anchor vs ha e).symm

theorem omegaComputedTerminalHullEdges_mono
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ v, InL v vs → InL v ws)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaComputedTerminalHullEdges anchor vs)) :
    InL e (omegaComputedTerminalHullEdges anchor ws) := by
  obtain ⟨v, hv, hsep⟩ :=
    (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mp he
  exact (omegaComputedTerminalHullEdges_mem_iff_anchor anchor ws e).mpr
    ⟨v, hsub v hv, hsep⟩

end Rootless
end LocalStar
