import Rootless_Global.G348SelectedFiniteInterpolation

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaIntrinsicMoveEdges : List OmegaCoMovingMove → List (OmegaOrientedEdge TreeN.zero)
  | [] => []
  | m :: ms => appL (omegaCoMovingCenterEdges m.vertex m.children) (omegaIntrinsicMoveEdges ms)

theorem omegaIntrinsicMoveEdges_cover : ∀ (moves : List OmegaCoMovingMove)
    (m : OmegaCoMovingMove), InL m moves → ∀ e,
      InL e (omegaCoMovingCenterEdges m.vertex m.children) →
      InL e (omegaIntrinsicMoveEdges moves) := by
  intro moves
  induction moves with
  | nil =>
    intro m hm
    exact False.elim hm
  | cons a as ih =>
    intro m hm e he
    cases hm with
    | inl h =>
      subst m
      exact inL_appL_left (omegaIntrinsicMoveEdges as) he
    | inr h =>
      exact inL_appL_right (omegaCoMovingCenterEdges a.vertex a.children) (ih m h e he)

theorem omegaIntrinsicVariationalPrinciple
    (root : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (U V : OmegaNode TreeN.zero → QStar)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → V x = 𝟘)
    (hside : OmegaSelectedSideConstant root cs V)
    (hsupport : ∃ vertices : List (OmegaNode TreeN.zero),
      (∀ v, InL v vertices → OmegaSelectedDescendant root cs v) ∧
      ∀ x, OmegaSelectedDescendant root cs x → ¬ InL x vertices → V x = 𝟘)
    (hK : ∀ v, OmegaSelectedDescendant root cs v → omegaSelectedNodeKirchhoff U v cs) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      omegaEnergyOn TreeN.zero (fun x => U x + V x) F =
        omegaEnergyOn TreeN.zero U F + omegaEnergyOn TreeN.zero V F ∧
      (omegaEnergyOn TreeN.zero (fun x => U x + V x) F = omegaEnergyOn TreeN.zero U F ↔
        ∀ x, V x = 𝟘) ∧
      ((∃ x, V x ≠ 𝟘) → omegaEnergyOn TreeN.zero U F <
        omegaEnergyOn TreeN.zero (fun x => U x + V x) F) := by
  obtain ⟨moves, hmoves, heq⟩ := (omegaFiniteCoMoving_intrinsic_iff root cs hcs V).mpr
    ⟨hout, hside, hsupport⟩
  let F := FTree.dedupL (omegaIntrinsicMoveEdges moves)
  have hF : NodupL F := FTree.nodup_dedupL _
  have hCover : ∀ m, InL m moves → ∀ e,
      InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F := by
    intro m hm e he
    exact (FTree.mem_dedupL _ e).mpr (omegaIntrinsicMoveEdges_cover moves m hm e he)
  have hKM : ∀ m, InL m moves → omegaSelectedNodeKirchhoff U m.vertex m.children := by
    intro m hm
    rw [(hmoves m hm).2]
    exact hK m.vertex (hmoves m hm).1
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · rw [heq]
    exact omegaFiniteCoMoving_energyGap U moves F hF hKM hCover
  · rw [heq]
    exact omegaFiniteCoMoving_energy_eq_iff_zero U moves F hF hKM hCover
  · intro ⟨x, hx⟩
    rw [heq] at hx ⊢
    exact omegaFiniteCoMoving_strict_energy U moves F hF hKM hCover x hx

theorem omegaBalancedSector_intrinsicVariationalPrinciple
    (b : TreeN) (z : TreeZ) (label : TreeN) (root : OmegaNode TreeN.zero)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘)
    (V : OmegaNode TreeN.zero → QStar)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → V x = 𝟘)
    (hside : OmegaSelectedSideConstant root (omegaSelectedChildIndices b) V)
    (hsupport : ∃ vertices : List (OmegaNode TreeN.zero),
      (∀ v, InL v vertices → OmegaSelectedDescendant root (omegaSelectedChildIndices b) v) ∧
      ∀ x, OmegaSelectedDescendant root (omegaSelectedChildIndices b) x →
        ¬ InL x vertices → V x = 𝟘) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      omegaEnergyOn TreeN.zero
        (fun x => omegaBalancedSidePotential b z label amplitude x + V x) F =
      omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label amplitude) F +
        omegaEnergyOn TreeN.zero V F ∧
      (omegaEnergyOn TreeN.zero
          (fun x => omegaBalancedSidePotential b z label amplitude x + V x) F =
        omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label amplitude) F ↔
        ∀ x, V x = 𝟘) ∧
      ((∃ x, V x ≠ 𝟘) →
        omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label amplitude) F <
          omegaEnergyOn TreeN.zero
            (fun x => omegaBalancedSidePotential b z label amplitude x + V x) F) := by
  apply omegaIntrinsicVariationalPrinciple root (omegaSelectedChildIndices b)
    (omegaSelectedChildIndices_nodup b)
    (omegaBalancedSidePotential b z label amplitude) V hout hside hsupport
  intro v _
  exact omegaBalancedSide_selectedNodeKirchhoff b z label amplitude hbal v

end Rootless
end LocalStar
