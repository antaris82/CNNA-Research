import Rootless_Global.G273RootCylinderCurrent
import Rootless_Global.G271SectorShellCurrent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- An individual selected Omega edge has exactly the first-sector
    amplitude times the drop of the unit-amplitude radial profile. -/
theorem omegaBalancedSide_selected_edge_drop_exact (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) :
    omegaEdgeDrop TreeN.zero (omegaBalancedSidePotential b z label amplitude)
      (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c) =
    amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))) *
      omegaSectorLevelDrop b (Word.depth w) 𝟙 := by
  have hf := omegaBalancedSide_edge_factor b z label amplitude z label hl
    (ArityEmbedding.wordOmega w) c.idx
  change omegaEdgeDrop TreeN.zero (omegaBalancedSidePotential b z label amplitude)
    (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c) =
      amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))) *
        omegaSectorLevelDrop b (Word.depth w) 𝟙
  have hE : omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c =
      (OmegaNode.side z label hl (ArityEmbedding.wordOmega w), c.idx) :=
    congrArg (fun v => (v, c.idx))
      (omegaSelectedWordNode_side_form _ _ _ hl w)
  rw [hE, hf, ← hE, omegaMatchedSide_selected_edge_drop]
  rfl

/-- The exact contribution of a single primitive edge is the first-sector
    square weight times the common radial squared drop. -/
theorem omegaBalancedSide_selected_edge_cost_exact (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) :
    omegaEdgeCost TreeN.zero (omegaBalancedSidePotential b z label amplitude)
      (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c) =
    (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))) *
      amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w)))) *
      (omegaSectorLevelDrop b (Word.depth w) 𝟙 *
        omegaSectorLevelDrop b (Word.depth w) 𝟙) := by
  unfold omegaEdgeCost
  rw [omegaBalancedSide_selected_edge_drop_exact, mul_mul_mul_comm]

/-- A finite level energy is represented by its actual oriented primitive
    Omega edges. The formula keeps first-sector labels visible; it does not
    assume independence or a completed end-boundary form. -/
theorem omegaBalancedSide_shell_energy_exact (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) (n : TreeN) :
    omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label amplitude)
      (omegaSectorLevelEdges TreeN.zero (OmegaNode.side z label hl [])
        (TreeN.succ b) n) =
    omegaWordLevelSum (TreeN.succ b) n (fun w =>
      FinSum.sumC (TreeN.succ b) (fun c =>
        (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))) *
          amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w)))) *
          (omegaSectorLevelDrop b (Word.depth w) 𝟙 *
            omegaSectorLevelDrop b (Word.depth w) 𝟙))) := by
  unfold omegaEnergyOn omegaSectorLevelEdges
  rw [sumL_bindL, ← omegaSectorWords_sum]
  apply sumL_congr
  intro w _
  rw [sectorSumMap, FinSum.sumC_eq_fold, ← sumL_eq_sumList]
  apply sumL_congr
  intro c _
  exact omegaBalancedSide_selected_edge_cost_exact b z label hl amplitude w c

end Rootless
end LocalStar
