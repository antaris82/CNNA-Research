import Rootless_Global.G90BranchStrictHullCardinality
import Rootless_Global.G74HullInsertion

open ListOps

namespace LocalStar
namespace Rootless

/-- Inserting any vertex of the computed hull leaves its primitive edge count
    unchanged. This uses the proved extensional hull equality and nodupness. -/
theorem omegaComputedHull_insert_vertex_count
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w) :
    countL (omegaComputedTerminalHullEdges anchor (w :: vs)) =
      countL (omegaComputedTerminalHullEdges anchor vs) := by
  apply omegaListCount_eq_of_same_members
    (omegaComputedTerminalHullEdges anchor (w :: vs))
    (omegaComputedTerminalHullEdges anchor vs)
    (omegaComputedTerminalHullEdges_nodup anchor (w :: vs))
    (omegaComputedTerminalHullEdges_nodup anchor vs)
  intro e
  exact omegaComputedHull_insert_vertex_mem_iff anchor vs w hw e

/-- The new root is itself a hull vertex, without an additional geometric
    premise. It can therefore be inserted in every recursive branch problem. -/
theorem omegaBranchGroup_insert_junction_count
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key : OmegaBranchKey) :
    countL (omegaComputedTerminalHullEdges w
      (w :: omegaBranchGroup w key vs)) =
    countL (omegaComputedTerminalHullEdges w
      (omegaBranchGroup w key vs)) := by
  exact omegaComputedHull_insert_vertex_count w
    (omegaBranchGroup w key vs) w (Or.inl rfl)

/-- Exact strict decrease for the *actual* recursive terminal list,
    including the junction as its new Dirichlet terminal. -/
theorem omegaComputedHullVertex_branch_with_junction_strict_count
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (w : OmegaNode TreeN.zero)
    (hw : OmegaComputedHullVertex anchor vs w)
    (hnot : ¬ InL w vs)
    (key : OmegaBranchKey) (hk : InL key (omegaBranchKeys w vs)) :
    TreeN.PathLT
      (countL (omegaComputedTerminalHullEdges w
        (w :: omegaBranchGroup w key vs)))
      (countL (omegaComputedTerminalHullEdges anchor vs)) := by
  rw [omegaBranchGroup_insert_junction_count w vs key]
  exact omegaComputedHullVertex_each_branch_strict_count
    anchor vs ha w hw hnot key hk

end Rootless
end LocalStar
