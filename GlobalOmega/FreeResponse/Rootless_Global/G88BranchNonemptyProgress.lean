import Rootless_Global.G87AllBranchHullAccounting
import Rootless_Global.G33ConfluentPathEnergy
import Rootless_Global.G79Cardinality

open ListOps

namespace LocalStar
namespace Rootless

/-- Distinct Omega vertices have a nonempty *computed* primitive pair hull.
    This uses the certified confluent-path length, not an abstract graph
    connectivity assumption. -/
theorem omegaComputedPairHullEdges_nonempty_of_ne
    (u v : OmegaNode TreeN.zero) (hne : u ≠ v) :
    ∃ e, InL e (omegaComputedPairHullEdges u v) := by
  let p := omegaComputedConfluentPath u v
  have hnonzero : omegaConfluentDistance p ≠ TreeN.zero :=
    omegaConfluentDistance_ne_zero u v p hne
  have hcount : countL (omegaComputedPairHullEdges u v) =
      omegaConfluentDistance p := by
    change countL (appL (omegaUpEdges u p.leftLength)
      (omegaUpEdges v p.rightLength)) = p.leftLength + p.rightLength
    rw [omegaListCount_appL, omegaUpEdges_count, omegaUpEdges_count]
  cases hlist : omegaComputedPairHullEdges u v with
  | nil =>
      rw [hlist] at hcount
      exact (hnonzero hcount.symm).elim
  | cons e es =>
      exact ⟨e, Or.inl rfl⟩

/-- A terminal distinct from the anchor forces a nonempty computed hull. -/
theorem omegaComputedTerminalHullEdges_nonempty_of_ne
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (x : OmegaNode TreeN.zero) (hx : InL x vs) (hne : w ≠ x) :
    ∃ e, InL e (omegaComputedTerminalHullEdges w vs) := by
  obtain ⟨e, he⟩ := omegaComputedPairHullEdges_nonempty_of_ne w x hne
  exact ⟨e, (omegaComputedTerminalHullEdges_mem_iff_anchor w vs e).mpr
    ⟨x, hx, (omegaComputedPairHullEdges_mem_iff w x e).mp he⟩⟩

/-- Every represented non-central Omega branch has at least one actual edge. -/
theorem omegaBranchGroup_hull_nonempty_of_noncenter
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key : OmegaBranchKey) (hne : key ≠ OmegaBranchKey.center)
    (x : OmegaNode TreeN.zero)
    (hx : InL x (omegaBranchGroup w key vs)) :
    ∃ e, InL e (omegaComputedTerminalHullEdges w
      (omegaBranchGroup w key vs)) := by
  have hxne : w ≠ x := by
    intro he
    have hk := ((omegaBranchGroup_mem_iff w x key vs).mp hx).2
    rw [← he, omegaBranchKey_self] at hk
    exact hne hk.symm
  exact omegaComputedTerminalHullEdges_nonempty_of_ne w
    (omegaBranchGroup w key vs) x hx hxne

/-- Distinct computed branch hulls form a genuinely disjoint edge list. -/
theorem omegaBranchGroup_twoHull_nodup
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey) (hko : key ≠ other) :
    NodupL (appL
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs))) := by
  apply nodup_appL_of_disj _ _
    (omegaComputedTerminalHullEdges_nodup w (omegaBranchGroup w key vs))
    (omegaComputedTerminalHullEdges_nodup w (omegaBranchGroup w other vs))
  intro e he ho
  exact hko (omegaBranchGroup_hull_edges_same_key w vs key other e he ho)

/-- Adding a represented non-central, distinct branch strictly increases
    the primitive edge-list count. This does not yet prove strict decrease
    relative to the *entire* computed terminal hull. -/
theorem omegaBranchGroup_twoHull_strict_count
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (key other : OmegaBranchKey)
    (hother : other ≠ OmegaBranchKey.center)
    (y : OmegaNode TreeN.zero)
    (hy : InL y (omegaBranchGroup w other vs)) :
    TreeN.PathLT
      (countL (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))
      (countL (appL
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w other vs)))) := by
  have hne := omegaBranchGroup_hull_nonempty_of_noncenter
    w vs other hother y hy
  rw [omegaListCount_appL]
  exact TreeN.lt_add_of_pos (omegaListCount_nonempty _ hne)

end Rootless
end LocalStar
