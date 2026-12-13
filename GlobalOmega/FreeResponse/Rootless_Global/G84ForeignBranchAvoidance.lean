import Rootless_Global.G83BranchGroupDisjoint

open ListOps

namespace LocalStar
namespace Rootless

/-- An edge of a different branch group cannot separate the junction from a
    terminal of this group. The statement concerns the actually computed
    primitive Omega hull, not an abstract disjointness assumption. -/
theorem omegaBranchGroup_foreign_edge_not_separating
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (hko : key ≠ other)
    (x : OmegaNode TreeN.zero)
    (hx : InL x (omegaBranchGroup w key vs))
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaComputedTerminalHullEdges w
      (omegaBranchGroup w other vs))) :
    ¬ omegaEdgeSeparatesTerminals e.1 e.2 w x := by
  intro hsep
  have hmine : InL e (omegaComputedTerminalHullEdges w
      (omegaBranchGroup w key vs)) :=
    (omegaComputedTerminalHullEdges_mem_iff_anchor w
      (omegaBranchGroup w key vs) e).mpr ⟨x, hx, hsep⟩
  exact hko (omegaBranchGroup_hull_edges_same_key
    w vs key other e hmine he)

/-- Hence the path from the junction to a terminal of one group does not
    contain any edge in another group's computed hull. -/
theorem omegaBranchGroup_foreign_hull_avoids_pairPath
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (hko : key ≠ other)
    (x : OmegaNode TreeN.zero)
    (hx : InL x (omegaBranchGroup w key vs))
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaComputedTerminalHullEdges w
      (omegaBranchGroup w other vs))) :
    ¬ InL e (omegaComputedPairHullEdges w x) := by
  intro hp
  exact omegaBranchGroup_foreign_edge_not_separating
    w vs key other hko x hx e he
    ((omegaComputedPairHullEdges_mem_iff w x e).mp hp)

end Rootless
end LocalStar
