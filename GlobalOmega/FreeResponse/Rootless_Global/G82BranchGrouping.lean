import Rootless_Global.G78BranchKey
import Rootless_Global.G80HullSplitProgress

open ListOps

namespace LocalStar
namespace Rootless

def omegaComputedBranchGroups (w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) : List (List (OmegaNode TreeN.zero)) :=
  mapL (fun key => omegaBranchGroup w key vs) (omegaBranchKeys w vs)

theorem omegaComputedBranchGroups_cover
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (x : OmegaNode TreeN.zero) :
    InL x vs ↔ InL x (bindL (fun group => group) (omegaComputedBranchGroups w vs)) := by
  constructor
  · intro hx
    have hk : InL (omegaBranchKey w x) (omegaBranchKeys w vs) :=
      (omegaBranchKeys_mem_iff w vs (omegaBranchKey w x)).mpr ⟨x, hx, rfl⟩
    apply (inL_bindL_iff (fun group : List (OmegaNode TreeN.zero) => group)
      (omegaComputedBranchGroups w vs) x).mpr
    refine ⟨omegaBranchGroup w (omegaBranchKey w x) vs, ?_, ?_⟩
    · exact inL_mapL (fun key => omegaBranchGroup w key vs) hk
    · exact omegaBranchGroup_complete w x vs hx
  · intro hx
    obtain ⟨group, hg, hxg⟩ :=
      (inL_bindL_iff (fun group : List (OmegaNode TreeN.zero) => group)
        (omegaComputedBranchGroups w vs) x).mp hx
    obtain ⟨key, _, he⟩ := inL_mapL_inv hg
    rw [he] at hxg
    exact ((omegaBranchGroup_mem_iff w x key vs).mp hxg).1

theorem omegaComputedHull_branchGroups_mem
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (w : OmegaNode TreeN.zero)
    (hw : OmegaComputedHullVertex anchor vs w)
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor vs) ↔
      ∃ group, InL group (omegaComputedBranchGroups w vs) ∧
        InL e (omegaComputedTerminalHullEdges w group) := by
  exact omegaComputedHull_vertex_groups_mem anchor vs ha w hw
    (omegaComputedBranchGroups w vs) (omegaComputedBranchGroups_cover w vs) e

end Rootless
end LocalStar
