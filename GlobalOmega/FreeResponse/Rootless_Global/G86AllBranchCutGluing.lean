import Rootless_Global.G85AnchoredCutGluing

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- For a duplicate-free family of coefficient lists, every foreign component
    whose cuts avoid the junction-terminal path cancels after anchoring.
    No pair of components is assumed to be a single branch. -/
theorem omegaFiniteCutGlue_bindL_trace
    {α : Type}
    (w x : OmegaNode TreeN.zero) (t : QStar)
    (C : α → List (OmegaOrientedEdge TreeN.zero × QStar))
    (keys : List α) (key : α)
    (hk : InL key keys) (hn : NodupL keys)
    (hforeign : ∀ other, InL other keys → other ≠ key →
      ∀ p, InL p (C other) →
        ¬ omegaEdgeSeparatesTerminals p.1.1 p.1.2 w x) :
    omegaFiniteCutGlue w t (bindL C keys) x =
      omegaFiniteCutGlue w t (C key) x := by
  revert hk hn hforeign
  induction keys with
  | nil =>
      intro hk _ _
      exact hk.elim
  | cons a rest ih =>
      intro hk hn hforeign
      cases hk with
      | inl h =>
          subst a
          have hrest : ∀ p, InL p (bindL C rest) →
              ¬ omegaEdgeSeparatesTerminals p.1.1 p.1.2 w x := by
            intro p hp
            obtain ⟨other, ho, hpo⟩ := (inL_bindL_iff C rest p).mp hp
            have hne : other ≠ key := by
              intro he
              have hmem : InL key rest := by
                rw [← he]
                exact ho
              exact hn.1 hmem
            exact hforeign other (Or.inr ho) hne p hpo
          change omegaFiniteCutGlue w t (appL (C key) (bindL C rest)) x =
            omegaFiniteCutGlue w t (C key) x
          exact omegaFiniteCutGlue_trace_of_unseparated w x t
            (C key) (bindL C rest) hrest
      | inr htail =>
          have hne : a ≠ key := by
            intro he
            have hmem : InL a rest := by
              rw [he]
              exact htail
            exact hn.1 hmem
          have hhead : ∀ p, InL p (C a) →
              ¬ omegaEdgeSeparatesTerminals p.1.1 p.1.2 w x :=
            hforeign a (Or.inl rfl) hne
          have hrest : ∀ other, InL other rest → other ≠ key →
              ∀ p, InL p (C other) →
                ¬ omegaEdgeSeparatesTerminals p.1.1 p.1.2 w x := by
            intro other ho hother p hp
            exact hforeign other (Or.inr ho) hother p hp
          calc
            omegaFiniteCutGlue w t (bindL C (a :: rest)) x =
                omegaFiniteCutGlue w t (appL (bindL C rest) (C a)) x :=
              omegaFiniteCutGlue_appL_comm w x t (C a) (bindL C rest)
            _ = omegaFiniteCutGlue w t (bindL C rest) x :=
              omegaFiniteCutGlue_trace_of_unseparated w x t
                (bindL C rest) (C a) hhead
            _ = omegaFiniteCutGlue w t (C key) x :=
              ih htail hn.2 hrest

/-- Actual primitive coefficient list of one computed Omega branch. -/
def omegaBranchCutCoordinates (w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (key : OmegaBranchKey) :
    List (OmegaOrientedEdge TreeN.zero × QStar) :=
  omegaGradientCutCoordinates (U key)
    (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))

/-- The list contains exactly those keys that occur among the terminals. -/
def omegaAllBranchCutCoordinates (w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar) :
    List (OmegaOrientedEdge TreeN.zero × QStar) :=
  bindL (omegaBranchCutCoordinates w vs U) (omegaBranchKeys w vs)

/-- All branches are anchored together at the same junction potential. -/
def omegaAllBranchCutGlue (w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (t : QStar) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutGlue w t (omegaAllBranchCutCoordinates w vs U)

theorem omegaBranchCutCoordinates_edges
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (key : OmegaBranchKey) :
    mapL Prod.fst (omegaBranchCutCoordinates w vs U key) =
      omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs) :=
  omegaGradientCutCoordinates_edges (U key) _

/-- Projection of a finite concatenation of computed coefficient blocks. -/
theorem omegaBranchCutCoordinates_keys_edges
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (keys : List OmegaBranchKey) :
    mapL Prod.fst (bindL (omegaBranchCutCoordinates w vs U) keys) =
      bindL (fun key => omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)) keys := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
      change mapL Prod.fst
          (appL (omegaBranchCutCoordinates w vs U key)
            (bindL (omegaBranchCutCoordinates w vs U) keys)) =
        appL (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))
          (bindL (fun other => omegaComputedTerminalHullEdges w
            (omegaBranchGroup w other vs)) keys)
      rw [mapL_appL, omegaBranchCutCoordinates_edges, ih]

theorem omegaAllBranchCutCoordinates_edges
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar) :
    mapL Prod.fst (omegaAllBranchCutCoordinates w vs U) =
      bindL (fun key => omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))
        (omegaBranchKeys w vs) :=
  omegaBranchCutCoordinates_keys_edges w vs U (omegaBranchKeys w vs)

/-- G83 ensures that no actual primitive edge is represented twice. -/
theorem omegaAllBranchCutCoordinates_nodup
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar) :
    NodupL (mapL Prod.fst (omegaAllBranchCutCoordinates w vs U)) := by
  rw [omegaAllBranchCutCoordinates_edges]
  rw [← omegaBindHull_mapBranchGroups w vs (omegaBranchKeys w vs)]
  exact omegaComputedBranchGroups_hull_nodup w vs

/-- Foreign contributions cannot disturb the trace of a given branch,
    even when every other branch is present simultaneously. -/
theorem omegaAllBranchCutGlue_group_trace
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (t : QStar) (key : OmegaBranchKey)
    (x : OmegaNode TreeN.zero)
    (hx : InL x (omegaBranchGroup w key vs))
    (hUw : U key w = t) :
    omegaAllBranchCutGlue w vs U t x = U key x := by
  have hk : InL key (omegaBranchKeys w vs) := by
    have hmem := ((omegaBranchGroup_mem_iff w x key vs).mp hx).1
    exact (omegaBranchKeys_mem_iff w vs key).mpr ⟨x, hmem,
      ((omegaBranchGroup_mem_iff w x key vs).mp hx).2⟩
  have hforeign : ∀ other, InL other (omegaBranchKeys w vs) →
      other ≠ key → ∀ p, InL p (omegaBranchCutCoordinates w vs U other) →
      ¬ omegaEdgeSeparatesTerminals p.1.1 p.1.2 w x := by
    intro other _ hne p hp
    have he : InL p.1 (omegaComputedTerminalHullEdges w
        (omegaBranchGroup w other vs)) := by
      rw [← omegaBranchCutCoordinates_edges w vs U other]
      exact inL_mapL Prod.fst hp
    exact omegaBranchGroup_foreign_edge_not_separating
      w vs key other (fun h => hne h.symm) x hx p.1 he
  have hsingle := omegaFiniteCutGlue_bindL_trace w x t
    (omegaBranchCutCoordinates w vs U) (omegaBranchKeys w vs) key hk
    (omegaBranchKeys_nodup w vs) hforeign
  calc
    omegaAllBranchCutGlue w vs U t x =
        omegaFiniteCutGlue w t (omegaBranchCutCoordinates w vs U key) x := hsingle
    _ = omegaFiniteCutTruncation w
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)) (U key) x := by
      unfold omegaFiniteCutGlue omegaFiniteCutTruncation omegaBranchCutCoordinates
      rw [hUw]
    _ = U key x :=
      omegaComputedTerminalHull_trace_preserved w (omegaBranchGroup w key vs)
        (U key) x hx

/-- Every prescribed terminal in the original list is reproduced. -/
theorem omegaAllBranchCutGlue_all_traces
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (t : QStar)
    (hU : ∀ key, InL key (omegaBranchKeys w vs) → U key w = t)
    (x : OmegaNode TreeN.zero) (hx : InL x vs) :
    omegaAllBranchCutGlue w vs U t x = U (omegaBranchKey w x) x := by
  have hk : InL (omegaBranchKey w x) (omegaBranchKeys w vs) :=
    (omegaBranchKeys_mem_iff w vs (omegaBranchKey w x)).mpr ⟨x, hx, rfl⟩
  exact omegaAllBranchCutGlue_group_trace w vs U t (omegaBranchKey w x)
    x (omegaBranchGroup_complete w x vs hx) (hU _ hk)

/-- The common junction value is retained regardless of the branch count. -/
theorem omegaAllBranchCutGlue_junction
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar) (t : QStar) :
    omegaAllBranchCutGlue w vs U t w = t :=
  omegaFiniteCutGlue_junction w t (omegaAllBranchCutCoordinates w vs U)

/-- Exact primitive energy additivity for every computed branch at once. -/
theorem omegaAllBranchCutGlue_energy
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar) (t : QStar) :
    omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs U t)
      (mapL Prod.fst (omegaAllBranchCutCoordinates w vs U)) =
    sumL (omegaBranchKeys w vs) (fun key =>
      omegaEnergyOn TreeN.zero (U key)
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) := by
  have hC := omegaAllBranchCutCoordinates_nodup w vs U
  calc
    omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs U t)
      (mapL Prod.fst (omegaAllBranchCutCoordinates w vs U)) =
      sumL (omegaAllBranchCutCoordinates w vs U) (fun p => p.2 * p.2) := by
        unfold omegaAllBranchCutGlue omegaFiniteCutGlue
        exact omegaFiniteCutSum_energyOn_exact _ _ hC
    _ = sumL (omegaBranchKeys w vs) (fun key =>
          sumL (omegaBranchCutCoordinates w vs U key) (fun p => p.2 * p.2)) :=
        sumL_bindL (omegaBranchCutCoordinates w vs U) (omegaBranchKeys w vs) _
    _ = sumL (omegaBranchKeys w vs) (fun key =>
          omegaEnergyOn TreeN.zero (U key)
            (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) := by
        apply sumL_congr
        intro key _
        exact (omegaComputedHull_energySquares w (omegaBranchGroup w key vs)
          (U key)).symm

/-- An independently constructed all-branch candidate is global finite-energy. -/
theorem omegaAllBranchCutGlue_globalBound
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar) (t : QStar) :
    omegaEnergyBound TreeN.zero (omegaAllBranchCutGlue w vs U t)
      (sumL (omegaBranchKeys w vs) (fun key =>
        omegaEnergyOn TreeN.zero (U key)
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)))) := by
  have hb := omegaFiniteCutGlue_globalBound_exact w t
    (omegaAllBranchCutCoordinates w vs U)
    (omegaAllBranchCutCoordinates_nodup w vs U)
  have heq : sumL (omegaAllBranchCutCoordinates w vs U) (fun p => p.2 * p.2) =
    sumL (omegaBranchKeys w vs) (fun key =>
      omegaEnergyOn TreeN.zero (U key)
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) := by
    calc
      _ = sumL (omegaBranchKeys w vs) (fun key =>
            sumL (omegaBranchCutCoordinates w vs U key) (fun p => p.2 * p.2)) :=
          sumL_bindL (omegaBranchCutCoordinates w vs U) (omegaBranchKeys w vs) _
      _ = _ := by
        apply sumL_congr
        intro key _
        exact (omegaComputedHull_energySquares w (omegaBranchGroup w key vs)
          (U key)).symm
  rw [heq] at hb
  exact hb

end Rootless
end LocalStar
