import Rootless_Global.G77ParentBranch
import Rootless_Global.G82BranchGrouping

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaBranchGroup_center_hull_empty
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaComputedTerminalHullEdges w
      (omegaBranchGroup w OmegaBranchKey.center vs))) : False := by
  obtain ⟨x, hx, hs⟩ := (omegaComputedTerminalHullEdges_mem_iff_anchor w
    (omegaBranchGroup w OmegaBranchKey.center vs) e).mp he
  have hk := ((omegaBranchGroup_mem_iff w x OmegaBranchKey.center vs).mp hx).2
  have hxw : x = w := (omegaBranchKey_center_iff w x).mp hk
  rw [hxw] at hs
  exact omegaEdgeSeparatesTerminals_irrefl e.1 e.2 w hs

theorem omegaBranchGroup_child_cone
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (c : TreeN)
    (x : OmegaNode TreeN.zero)
    (hx : InL x (omegaBranchGroup w (OmegaBranchKey.child c) vs)) :
    OmegaInCone TreeN.zero (omegaStep TreeN.zero w c) x := by
  exact (omegaBranchKey_child_iff_cone w x c).mp
    ((omegaBranchGroup_mem_iff w x (OmegaBranchKey.child c) vs).mp hx).2

theorem omegaBranchGroup_parent_avoids_cone
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (c : TreeN)
    (x : OmegaNode TreeN.zero)
    (hx : InL x (omegaBranchGroup w OmegaBranchKey.parent vs)) :
    ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero w c) x := by
  have hk := ((omegaBranchGroup_mem_iff w x OmegaBranchKey.parent vs).mp hx).2
  have hxw : x ≠ w := by
    intro he
    subst x
    rw [omegaBranchKey_self w] at hk
    cases hk
  exact ((omegaBranchKey_parent_iff_no_child_cone w x hxw).mp hk) c

theorem omegaBranchGroup_hull_edges_same_key
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (e : OmegaOrientedEdge TreeN.zero)
    (hk : InL e (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
    (ho : InL e (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs))) :
    key = other := by
  cases key with
  | center => exact (omegaBranchGroup_center_hull_empty w vs e hk).elim
  | parent =>
      cases other with
      | center => exact (omegaBranchGroup_center_hull_empty w vs e ho).elim
      | parent => rfl
      | child c =>
          exact (omegaComputedHull_child_outside_disjoint w c
            (omegaBranchGroup w (OmegaBranchKey.child c) vs)
            (omegaBranchGroup w OmegaBranchKey.parent vs)
            (omegaBranchGroup_child_cone w vs c)
            (omegaBranchGroup_parent_avoids_cone w vs c) e ho hk).elim
  | child c =>
      cases other with
      | center => exact (omegaBranchGroup_center_hull_empty w vs e ho).elim
      | parent =>
          exact (omegaComputedHull_child_outside_disjoint w c
            (omegaBranchGroup w (OmegaBranchKey.child c) vs)
            (omegaBranchGroup w OmegaBranchKey.parent vs)
            (omegaBranchGroup_child_cone w vs c)
            (omegaBranchGroup_parent_avoids_cone w vs c) e hk ho).elim
      | child d =>
          by_cases hcd : c = d
          · subst d
            rfl
          · exact (omegaComputedHull_distinct_child_cones_disjoint w c d hcd
              (omegaBranchGroup w (OmegaBranchKey.child c) vs)
              (omegaBranchGroup w (OmegaBranchKey.child d) vs)
              (omegaBranchGroup_child_cone w vs c)
              (omegaBranchGroup_child_cone w vs d) e hk ho).elim

theorem omegaBindHull_mapBranchGroups
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (keys : List OmegaBranchKey) :
    bindL (omegaComputedTerminalHullEdges w)
      (mapL (fun key => omegaBranchGroup w key vs) keys) =
    bindL (fun key => omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)) keys := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
      change appL (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))
        (bindL (omegaComputedTerminalHullEdges w)
          (mapL (fun key => omegaBranchGroup w key vs) keys)) =
        appL (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))
          (bindL (fun key => omegaComputedTerminalHullEdges w
            (omegaBranchGroup w key vs)) keys)
      rw [ih]

theorem omegaComputedBranchGroups_hull_nodup
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) :
    NodupL (bindL (omegaComputedTerminalHullEdges w) (omegaComputedBranchGroups w vs)) := by
  unfold omegaComputedBranchGroups
  rw [omegaBindHull_mapBranchGroups]
  exact nodup_bindL
    (fun key => omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))
    (omegaBranchKeys_nodup w vs)
    (fun key => omegaComputedTerminalHullEdges_nodup w (omegaBranchGroup w key vs))
    (omegaBranchGroup_hull_edges_same_key w vs)

end Rootless
end LocalStar
