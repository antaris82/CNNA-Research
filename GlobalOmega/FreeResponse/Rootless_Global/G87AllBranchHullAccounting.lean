import Rootless_Global.G86AllBranchCutGluing

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The all-branch coefficient carrier is exactly the computed Omega hull,
    whenever the junction belongs to that hull. This is equality of edge
    membership, not a claim that the enumeration order is preserved. -/
theorem omegaAllBranchCutCoordinates_hull_mem
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (mapL Prod.fst (omegaAllBranchCutCoordinates w vs U)) ↔
      InL e (omegaComputedTerminalHullEdges anchor vs) := by
  calc
    InL e (mapL Prod.fst (omegaAllBranchCutCoordinates w vs U)) ↔
      InL e (bindL (fun key => omegaComputedTerminalHullEdges w
        (omegaBranchGroup w key vs)) (omegaBranchKeys w vs)) := by
          rw [omegaAllBranchCutCoordinates_edges]
    _ ↔ InL e (bindL (omegaComputedTerminalHullEdges w)
          (omegaComputedBranchGroups w vs)) := by
          unfold omegaComputedBranchGroups
          rw [omegaBindHull_mapBranchGroups w vs (omegaBranchKeys w vs)]
    _ ↔ ∃ group, InL group (omegaComputedBranchGroups w vs) ∧
          InL e (omegaComputedTerminalHullEdges w group) :=
          inL_bindL_iff (omegaComputedTerminalHullEdges w)
            (omegaComputedBranchGroups w vs) e
    _ ↔ InL e (omegaComputedTerminalHullEdges anchor vs) :=
          (omegaComputedHull_branchGroups_mem anchor vs ha w hw e).symm

/-- The computed original hull, rather than an artificial list of edges,
    has exactly the sum of all group energies of the glued potential. -/
theorem omegaAllBranchCutGlue_energy_hull
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar) (t : QStar) :
    omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs U t)
      (omegaComputedTerminalHullEdges anchor vs) =
    sumL (omegaBranchKeys w vs) (fun key =>
      omegaEnergyOn TreeN.zero (U key)
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) := by
  calc
    omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs U t)
      (omegaComputedTerminalHullEdges anchor vs) =
      omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs U t)
        (mapL Prod.fst (omegaAllBranchCutCoordinates w vs U)) := by
          apply omegaEnergyOn_perm TreeN.zero
            (omegaAllBranchCutGlue w vs U t) _ _
            (omegaComputedTerminalHullEdges_nodup anchor vs)
            (omegaAllBranchCutCoordinates_nodup w vs U)
          intro e
          exact (omegaAllBranchCutCoordinates_hull_mem anchor vs ha w hw U e).symm
    _ = sumL (omegaBranchKeys w vs) (fun key =>
        omegaEnergyOn TreeN.zero (U key)
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) :=
      omegaAllBranchCutGlue_energy w vs U t

/-- Only structural list recursion is needed to reindex the group energies. -/
private theorem omegaAllBranch_sumL_mapL
    {α β : Type} (f : α → β) (l : List α) (g : β → QStar) :
    sumL (mapL f l) g = sumL l (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      change g (f a) + sumL (mapL f l) g =
        g (f a) + sumL l (fun x => g (f x))
      rw [ih]

/-- When all branch coefficients originate from the same potential, gluing
    preserves its exact energy on the original hull. No minimizer is assumed. -/
theorem omegaAllBranchCutGlue_energy_same_potential
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (U : OmegaNode TreeN.zero → QStar) (t : QStar) :
    omegaEnergyOn TreeN.zero
      (omegaAllBranchCutGlue w vs (fun _ => U) t)
      (omegaComputedTerminalHullEdges anchor vs) =
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) := by
  have hgroups :
      sumL (omegaBranchKeys w vs) (fun key =>
        omegaEnergyOn TreeN.zero U
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) =
      sumL (omegaComputedBranchGroups w vs) (fun group =>
        omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges w group)) := by
    exact (omegaAllBranch_sumL_mapL
      (fun key => omegaBranchGroup w key vs) (omegaBranchKeys w vs)
      (fun group => omegaEnergyOn TreeN.zero U
        (omegaComputedTerminalHullEdges w group))).symm
  have hsplit := omegaComputedHull_vertex_groups_energy_of_nodup
    anchor vs ha w hw (omegaComputedBranchGroups w vs)
    (omegaComputedBranchGroups_cover w vs)
    (omegaComputedBranchGroups_hull_nodup w vs) U
  calc
    omegaEnergyOn TreeN.zero
      (omegaAllBranchCutGlue w vs (fun _ => U) t)
      (omegaComputedTerminalHullEdges anchor vs) =
      sumL (omegaBranchKeys w vs) (fun key =>
        omegaEnergyOn TreeN.zero U
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) :=
      omegaAllBranchCutGlue_energy_hull anchor vs ha w hw (fun _ => U) t
    _ = sumL (omegaComputedBranchGroups w vs) (fun group =>
          omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges w group)) :=
      hgroups
    _ = omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) :=
      hsplit.symm

/-- A single potential can be reassembled from all its actual branch cuts
    without altering any prescribed terminal value, provided the common
    junction is normalized to the original value. -/
theorem omegaAllBranchCutGlue_reproduces_potential
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (t : QStar)
    (hUw : U w = t)
    (x : OmegaNode TreeN.zero) (hx : InL x vs) :
    omegaAllBranchCutGlue w vs (fun _ => U) t x = U x := by
  exact omegaAllBranchCutGlue_all_traces w vs (fun _ => U) t
    (fun _ _ => hUw) x hx

end Rootless
end LocalStar
