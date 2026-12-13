import Rootless_Global.G0j4OuterUniquenessRetraction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {axis : Child b}

theorem omegaChart_exterior_energy_gap
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hB : T.BNonempty C.terminals.memB)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar) (M : QStar)
    (hTrace : ∀ w, InL w T.verts → C.terminals.memB w = true →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U M)
    (e : OmegaOrientedEdge axis.idx)
    (he : ¬ InL e (mapL (omegaChartOrientedEdge C) T.edges)) :
    omegaEdgeCost axis.idx U e +
      FTree.energyT T (FTree.harm T C.terminals.memB f) ≤ M := by
  have hmin : FTree.energyT T (FTree.harm T C.terminals.memB f) ≤
      FTree.energyT T (fun w => U (omegaChartVertex C w)) :=
    FTree.harm_energy_min T hB f
      (fun w => U (omegaChartVertex C w)) hTrace
  have hn : NodupL (e :: mapL (omegaChartOrientedEdge C) T.edges) :=
    ⟨he, omegaChartOrientedEdges_nodup C T⟩
  have hfull := hBound (e :: mapL (omegaChartOrientedEdge C) T.edges) hn
  have hfull' : omegaEdgeCost axis.idx U e +
      FTree.energyT T (fun w => U (omegaChartVertex C w)) ≤ M := by
    change omegaEdgeCost axis.idx U e +
      omegaEnergyOn axis.idx U (mapL (omegaChartOrientedEdge C) T.edges) ≤ M at hfull
    rw [omegaChartEnergy_eq C T U] at hfull
    exact hfull
  exact TOField.le_trans
    (TOField.add_le_add_left (omegaEdgeCost axis.idx U e) hmin) hfull'

theorem omegaChart_exterior_cost_le_excess
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hB : T.BNonempty C.terminals.memB)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar) (M : QStar)
    (hTrace : ∀ w, InL w T.verts → C.terminals.memB w = true →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U M)
    (e : OmegaOrientedEdge axis.idx)
    (he : ¬ InL e (mapL (omegaChartOrientedEdge C) T.edges)) :
    omegaEdgeCost axis.idx U e ≤
      M + -FTree.energyT T (FTree.harm T C.terminals.memB f) := by
  let E := FTree.energyT T (FTree.harm T C.terminals.memB f)
  have hgap : omegaEdgeCost axis.idx U e + E ≤ M :=
    omegaChart_exterior_energy_gap C T hB f U M hTrace hBound e he
  have hadd := TOField.add_le_add_right (-E) hgap
  have hc : (omegaEdgeCost axis.idx U e + E) + -E =
      omegaEdgeCost axis.idx U e := by
    rw [add_assoc, add_neg_cancel, add_zero]
  rw [hc] at hadd
  exact hadd

theorem omegaChart_optimal_noExteriorDrop
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hB : T.BNonempty C.terminals.memB)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar)
    (hTrace : ∀ w, InL w T.verts → C.terminals.memB w = true →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U
      (FTree.energyT T (FTree.harm T C.terminals.memB f)))
    (e : OmegaOrientedEdge axis.idx)
    (he : ¬ InL e (mapL (omegaChartOrientedEdge C) T.edges)) :
    omegaEdgeDrop axis.idx U e = 𝟘 := by
  let E := FTree.energyT T (FTree.harm T C.terminals.memB f)
  have hgap : omegaEdgeCost axis.idx U e + E ≤ E :=
    omegaChart_exterior_energy_gap C T hB f U E hTrace hBound e he
  have hle : omegaEdgeCost axis.idx U e ≤ 𝟘 :=
    TOField.le_of_add_le_add_right (by
      calc
        omegaEdgeCost axis.idx U e + E ≤ E := hgap
        _ = 𝟘 + E := (zero_add E).symm)
  have hn : 𝟘 ≤ omegaEdgeCost axis.idx U e := mul_self_nonneg _
  have hz : omegaEdgeCost axis.idx U e = 𝟘 :=
    TOField.le_antisymm hle hn
  change omegaEdgeDrop axis.idx U e * omegaEdgeDrop axis.idx U e = 𝟘 at hz
  exact eq_zero_of_mul_self_eq_zero hz

theorem omegaChart_optimal_finiteGradient
    (C : OmegaFiniteResponseChart b axis) (T : FTree b)
    (hB : T.BNonempty C.terminals.memB)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar)
    (hTrace : ∀ w, InL w T.verts → C.terminals.memB w = true →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U
      (FTree.energyT T (FTree.harm T C.terminals.memB f))) :
    omegaFiniteGradient axis.idx U := by
  refine ⟨mapL (omegaChartOrientedEdge C) T.edges, ?_⟩
  intro e he
  exact omegaChart_optimal_noExteriorDrop C T hB f U hTrace hBound e he

theorem omegaChartHull_exterior_energy_gap
    (C : OmegaFiniteResponseChart b axis)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar) (M : QStar)
    (hTrace : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U M)
    (e : OmegaOrientedEdge axis.idx)
    (he : ¬ InL e
      (mapL (omegaChartOrientedEdge C) (FTree.hull C.terminals).edges)) :
    omegaEdgeCost axis.idx U e +
      FTree.energyT (FTree.hull C.terminals)
        (FTree.harm (FTree.hull C.terminals) C.terminals.memB f) ≤ M := by
  apply omegaChart_exterior_energy_gap C (FTree.hull C.terminals)
    (FTree.hull_bnonempty C.terminals) f U M
  · intro w _ hw
    exact hTrace w (FTree.terminal_mem_list hw)
  · exact hBound
  · exact he

theorem omegaChartHull_optimal_finiteGradient
    (C : OmegaFiniteResponseChart b axis)
    (f : Word (Child b) → QStar)
    (U : OmegaNode axis.idx → QStar)
    (hTrace : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound axis.idx U
      (FTree.energyT (FTree.hull C.terminals)
        (FTree.harm (FTree.hull C.terminals) C.terminals.memB f))) :
    omegaFiniteGradient axis.idx U := by
  apply omegaChart_optimal_finiteGradient C (FTree.hull C.terminals)
    (FTree.hull_bnonempty C.terminals) f U
  · intro w _ hw
    exact hTrace w (FTree.terminal_mem_list hw)
  · exact hBound

end Rootless
end LocalStar
