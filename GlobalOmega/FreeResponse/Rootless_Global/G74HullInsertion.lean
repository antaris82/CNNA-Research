import Rootless_Global.G69SplitGeometry
import Rootless_Global.G67ComputedHullEdgeAccounting

open ListOps

namespace LocalStar
namespace Rootless

def OmegaComputedHullVertex (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (w : OmegaNode TreeN.zero) : Prop :=
  w = anchor ∨ ∃ e, InL e (omegaComputedTerminalHullEdges anchor vs) ∧
    (w = e.1 ∨ w = omegaStep TreeN.zero e.1 e.2)

theorem omegaUpEdges_endpoints_cone_iff_avoiding
    (u : OmegaNode TreeN.zero) (e f : OmegaOrientedEdge TreeN.zero) :
    ∀ n : TreeN, ¬ InL e (omegaUpEdges u n) → InL f (omegaUpEdges u n) →
      (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) u ↔
        OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) f.1) ∧
      (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) u ↔
        OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2)
          (omegaStep TreeN.zero f.1 f.2)) := by
  intro n
  induction n generalizing u with
  | nil =>
      intro _ hf
      exact hf.elim
  | cons c n ih =>
      cases c
      intro hnot hf
      change ¬ InL e ((omegaParent TreeN.zero u, omegaIncoming TreeN.zero u) ::
        omegaUpEdges (omegaParent TreeN.zero u) n) at hnot
      change InL f ((omegaParent TreeN.zero u, omegaIncoming TreeN.zero u) ::
        omegaUpEdges (omegaParent TreeN.zero u) n) at hf
      have hhead : (omegaParent TreeN.zero u, omegaIncoming TreeN.zero u) ≠ e := by
        intro h
        exact hnot (Or.inl h.symm)
      have htail : ¬ InL e (omegaUpEdges (omegaParent TreeN.zero u) n) := by
        intro h
        exact hnot (Or.inr h)
      have hstep := omegaCone_parent_iff_away_from_edge e u hhead
      cases hf with
      | inl hf =>
          subst f
          constructor
          · exact hstep
          · rw [omegaStep_parent]
      | inr hf =>
          have hh := ih (omegaParent TreeN.zero u) htail hf
          exact ⟨hstep.trans hh.1, hstep.trans hh.2⟩

theorem omegaComputedPairHullEndpoints_cone_iff_avoiding
    (u v : OmegaNode TreeN.zero) (e f : OmegaOrientedEdge TreeN.zero)
    (hnot : ¬ InL e (omegaComputedPairHullEdges u v))
    (hf : InL f (omegaComputedPairHullEdges u v)) :
    (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) u ↔
      OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) f.1) ∧
    (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) u ↔
      OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2)
        (omegaStep TreeN.zero f.1 f.2)) := by
  let p := omegaComputedConfluentPath u v
  change ¬ InL e (appL (omegaUpEdges u p.leftLength) (omegaUpEdges v p.rightLength)) at hnot
  change InL f (appL (omegaUpEdges u p.leftLength) (omegaUpEdges v p.rightLength)) at hf
  have hleft : ¬ InL e (omegaUpEdges u p.leftLength) := by
    intro he
    exact hnot (inL_appL_left (omegaUpEdges v p.rightLength) he)
  have hright : ¬ InL e (omegaUpEdges v p.rightLength) := by
    intro he
    exact hnot (inL_appL_right (omegaUpEdges u p.leftLength) he)
  cases inL_appL_cases _ _ hf with
  | inl hf =>
      exact omegaUpEdges_endpoints_cone_iff_avoiding u e f p.leftLength hleft hf
  | inr hf =>
      have hl := omegaUpEdges_cone_iff_avoiding u e p.leftLength hleft
      have hr := omegaUpEdges_cone_iff_avoiding v e p.rightLength hright
      rw [p.leftAt] at hl
      rw [p.rightAt] at hr
      have hv := omegaUpEdges_endpoints_cone_iff_avoiding v e f p.rightLength hright hf
      have huv := hl.trans hr.symm
      exact ⟨huv.trans hv.1, huv.trans hv.2⟩

theorem omegaComputedHullVertex_cone_iff_avoiding
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (e : OmegaOrientedEdge TreeN.zero)
    (hnot : ¬ InL e (omegaComputedTerminalHullEdges anchor vs)) :
    OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) anchor ↔
      OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) w := by
  cases hw with
  | inl hw =>
      rw [hw]
  | inr hw =>
      obtain ⟨f, hf, hw⟩ := hw
      obtain ⟨v, hv, hf⟩ := (omegaComputedHull_pairwisePathSupport anchor vs f).mp hf
      have hnotPair : ¬ InL e (omegaComputedPairHullEdges anchor v) := by
        intro he
        apply hnot
        exact (omegaComputedHull_pairwisePathSupport anchor vs e).mpr ⟨v, hv, he⟩
      have hsides := omegaComputedPairHullEndpoints_cone_iff_avoiding anchor v e f hnotPair hf
      cases hw with
      | inl hw => rw [hw]; exact hsides.1
      | inr hw => rw [hw]; exact hsides.2

theorem omegaComputedHullVertex_separation_subset
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : omegaEdgeSeparatesTerminals e.1 e.2 anchor w) :
    InL e (omegaComputedTerminalHullEdges anchor vs) := by
  cases hm : memB e (omegaComputedTerminalHullEdges anchor vs) with
  | true => exact (memB_iff e _).mp hm
  | false =>
      have hnot : ¬ InL e (omegaComputedTerminalHullEdges anchor vs) := by
        intro hx
        have hx' := (memB_iff e _).mpr hx
        rw [hm] at hx'
        cases hx'
      have hh := omegaComputedHullVertex_cone_iff_avoiding anchor vs w hw e hnot
      cases he with
      | inl he => exact (he.1 (hh.mpr he.2)).elim
      | inr he => exact (he.2 (hh.mp he.1)).elim

theorem omegaComputedHull_insert_vertex_mem_iff
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedTerminalHullEdges anchor (w :: vs)) ↔
      InL e (omegaComputedTerminalHullEdges anchor vs) := by
  constructor
  · intro he
    obtain ⟨x, hx, hs⟩ :=
      (omegaComputedTerminalHullEdges_mem_iff_anchor anchor (w :: vs) e).mp he
    cases hx with
    | inl hx =>
        subst x
        exact omegaComputedHullVertex_separation_subset anchor vs w hw e hs
    | inr hx =>
        exact (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mpr ⟨x, hx, hs⟩
  · intro he
    apply (omegaComputedTerminalHullEdges_mem_iff_anchor anchor (w :: vs) e).mpr
    obtain ⟨x, hx, hs⟩ :=
      (omegaComputedTerminalHullEdges_mem_iff_anchor anchor vs e).mp he
    exact ⟨x, Or.inr hx, hs⟩

theorem omegaComputedHull_insert_vertex_energy
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (w : OmegaNode TreeN.zero) (hw : OmegaComputedHullVertex anchor vs w)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor (w :: vs)) =
      omegaEnergyOn TreeN.zero U (omegaComputedTerminalHullEdges anchor vs) := by
  apply omegaEnergyOn_perm TreeN.zero U _ _
    (omegaComputedTerminalHullEdges_nodup anchor (w :: vs))
    (omegaComputedTerminalHullEdges_nodup anchor vs)
  intro e
  exact omegaComputedHull_insert_vertex_mem_iff anchor vs w hw e

end Rootless
end LocalStar
