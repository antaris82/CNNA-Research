import Rootless_Global.G363BinaryOmegaCapacity
import Rootless_Global.G352UnaryTraceCompletion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaBinaryChart_depth_map (ι : Child omegaBinaryAlphabet → TreeN)
    (w : Word (Child omegaBinaryAlphabet)) : Word.depth (mapL ι w) = Word.depth w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change TreeN.succ (Word.depth (mapL ι w)) = TreeN.succ (Word.depth w)
    rw [ih]

theorem omegaBinaryChartNode_height (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (w : Word (Child omegaBinaryAlphabet)) :
    omegaHeight TreeN.zero (omegaBinaryChartNode root ι w) =
      omegaHeight TreeN.zero root + TreeZ.ofN (Word.depth w) := by
  unfold omegaBinaryChartNode
  rw [omegaHeight_descend, omegaBinaryChart_depth_map]

theorem omegaBinaryChartNode_avoids_finite (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (v : OmegaNode TreeN.zero)
    (centres : List (OmegaNode TreeN.zero)) (hv : InL v centres)
    (w : Word (Child omegaBinaryAlphabet))
    (hw : Word.depth w = omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) centres) :
    omegaBinaryChartNode root ι w ≠ v := by
  intro he
  let ρ := omegaUnarySelectedRay root TreeN.zero
  have hh := congrArg (omegaHeight TreeN.zero) he
  rw [omegaBinaryChartNode_height, hw] at hh
  have hd : omegaHeight TreeN.zero v + -(omegaHeight TreeN.zero root) =
      TreeZ.ofN (omegaFiniteCutBound ρ centres) := by
    rw [← hh, add_comm (omegaHeight TreeN.zero root), add_assoc, add_neg_cancel, add_zero]
  have hp := congrArg TreeZ.pos hd
  change omegaForwardAvoidBound ρ v =
    (TreeZ.ofN (omegaFiniteCutBound ρ centres)).pos at hp
  rw [omegaOfN_pos] at hp
  have hlt := omegaFiniteCutBound_gt_mem ρ centres v hv
  rw [hp] at hlt
  exact TreeN.lt_irrefl _ hlt

theorem omegaFiniteCoMoving_binary_leaf_zero (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (moves : List OmegaCoMovingMove)
    (hmoves : ∀ m, InL m moves → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs)
    (ι : Child omegaBinaryAlphabet → TreeN)
    (hι : ∀ c, InL (ι c) cs)
    (w : Word (Child omegaBinaryAlphabet))
    (hw : InL w (omegaSectorWords omegaBinaryAlphabet
      (omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero)
        (mapL (fun m : OmegaCoMovingMove => m.vertex) moves)))) :
    omegaFiniteCoMovingPotential moves (omegaBinaryChartNode root ι w) = 𝟘 := by
  apply omegaFiniteCoMoving_selectedSubtree_zero_off_centres root cs hcs moves hmoves
  · exact omegaBinaryChartNode_selected root cs ι hι w
  · intro m hm
    apply omegaBinaryChartNode_avoids_finite root ι m.vertex
      (mapL (fun m : OmegaCoMovingMove => m.vertex) moves)
      (inL_mapL (fun m : OmegaCoMovingMove => m.vertex) hm) w
    exact omegaSectorWords_depth _ _ _ hw

theorem omegaFiniteCoMoving_binary_capacity (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (moves : List OmegaCoMovingMove)
    (hmoves : ∀ m, InL m moves → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs)
    (c₀ c₁ : TreeN) (hne : c₀ ≠ c₁) (h₀ : InL c₀ cs) (h₁ : InL c₁ cs)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero (omegaFiniteCoMovingPotential moves) M) :
    omegaFiniteCoMovingPotential moves root * omegaFiniteCoMovingPotential moves root ≤ M := by
  have h := omegaBinaryChosenCut_capacity_global root c₀ c₁ hne
    (omegaFiniteCoMovingPotential moves) 𝟘 M
    (omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero)
      (mapL (fun m : OmegaCoMovingMove => m.vertex) moves))
    (omegaFiniteCoMoving_binary_leaf_zero root cs hcs moves hmoves
      (omegaBinaryPairEmbedding c₀ c₁) (omegaBinaryPairEmbedding_selected cs c₀ c₁ h₀ h₁)) hM
  rw [neg_zero, add_zero] at h
  exact h

theorem omegaSelectedDescendant_compose (root v x : OmegaNode TreeN.zero)
    (cs : List TreeN) (hv : OmegaSelectedDescendant root cs v)
    (hx : OmegaSelectedDescendant v cs x) : OmegaSelectedDescendant root cs x := by
  induction hx with
  | origin => exact hv
  | child h c hc ih => exact OmegaSelectedDescendant.child ih c hc

theorem omegaFiniteCoMoving_binary_capacity_at_selected (root v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (moves : List OmegaCoMovingMove)
    (hmoves : ∀ m, InL m moves → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs)
    (hv : OmegaSelectedDescendant root cs v)
    (c₀ c₁ : TreeN) (hne : c₀ ≠ c₁) (h₀ : InL c₀ cs) (h₁ : InL c₁ cs)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero (omegaFiniteCoMovingPotential moves) M) :
    omegaFiniteCoMovingPotential moves v * omegaFiniteCoMovingPotential moves v ≤ M := by
  let ι := omegaBinaryPairEmbedding c₀ c₁
  let centres := mapL (fun m : OmegaCoMovingMove => m.vertex) moves
  let N := omegaFiniteCutBound (omegaUnarySelectedRay v TreeN.zero) centres
  have hz : ∀ w, InL w (omegaSectorWords omegaBinaryAlphabet N) →
      omegaFiniteCoMovingPotential moves (omegaBinaryChartNode v ι w) = 𝟘 := by
    intro w hw
    apply omegaFiniteCoMoving_selectedSubtree_zero_off_centres root cs hcs moves hmoves
    · exact omegaSelectedDescendant_compose root v _ cs hv
        (omegaBinaryChartNode_selected v cs ι (omegaBinaryPairEmbedding_selected cs c₀ c₁ h₀ h₁) w)
    · intro m hm
      exact omegaBinaryChartNode_avoids_finite v ι m.vertex centres
        (inL_mapL (fun m : OmegaCoMovingMove => m.vertex) hm) w
        (omegaSectorWords_depth _ _ _ hw)
  have h := omegaBinaryChosenCut_capacity_global v c₀ c₁ hne
    (omegaFiniteCoMovingPotential moves) 𝟘 M N hz hM
  rw [neg_zero, add_zero] at h
  exact h

end Rootless
end LocalStar
