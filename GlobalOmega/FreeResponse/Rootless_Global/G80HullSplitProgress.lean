import Rootless_Global.G74HullInsertion

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaComputedHull_reanchor_to_vertex_mem_iff
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      InL e (omegaComputedTerminalHullEdges w vs) := by
  have h1 := omegaComputedHull_insert_vertex_mem_iff anchor vs w hw e
  have h2 := omegaComputedHull_terminal_anchor_invariant anchor w (w :: vs)
    (Or.inr ha) (Or.inl rfl) e
  have h3 := omegaComputedHull_insert_vertex_mem_iff w vs w (Or.inl rfl) e
  exact h1.symm.trans (h2.trans h3)

theorem omegaComputedHull_reanchor_to_vertex_energy
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) =
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges w vs) := by
  apply omegaEnergyOn_perm TreeN.zero U _ _
    (omegaComputedTerminalHullEdges_nodup anchor vs)
    (omegaComputedTerminalHullEdges_nodup w vs)
  intro e
  exact omegaComputedHull_reanchor_to_vertex_mem_iff anchor vs ha w hw e

theorem omegaComputedHull_vertex_groups_mem
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (groups : List (List (OmegaNode TreeN.zero)))
    (hcover : ∀ v, InL v vs ↔ InL v (bindL (fun group => group) groups))
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      ∃ group, InL group groups ∧
        InL e (omegaComputedTerminalHullEdges w group) := by
  have h1 := omegaComputedHull_reanchor_to_vertex_mem_iff anchor vs ha w hw e
  have h2 := omegaComputedHull_terminal_set_congr w vs
    (bindL (fun group => group) groups) hcover e
  exact h1.trans (h2.trans (omegaComputedHull_groups_mem w groups e))

theorem omegaComputedHull_vertex_groups_energy_of_nodup
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (groups : List (List (OmegaNode TreeN.zero)))
    (hcover : ∀ v, InL v vs ↔ InL v (bindL (fun group => group) groups))
    (hdisjoint : NodupL (bindL (omegaComputedTerminalHullEdges w) groups))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) =
      sumL groups (fun group =>
        omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges w group)) := by
  calc
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) =
        omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges w vs) :=
      omegaComputedHull_reanchor_to_vertex_energy anchor vs ha w hw U
    _ = omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges w (bindL (fun group => group) groups)) := by
      apply omegaEnergyOn_perm TreeN.zero U _ _
        (omegaComputedTerminalHullEdges_nodup w vs)
        (omegaComputedTerminalHullEdges_nodup w _)
      intro e
      exact omegaComputedHull_terminal_set_congr w vs
        (bindL (fun group => group) groups) hcover e
    _ = sumL groups (fun group =>
        omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges w group)) :=
      omegaComputedHull_groups_energy_of_nodup w groups hdisjoint U

end Rootless
end LocalStar
