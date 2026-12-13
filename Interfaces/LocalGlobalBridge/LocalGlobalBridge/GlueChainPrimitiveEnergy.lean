import LocalGlobalBridge.WordConePrimitiveEnergy
import LocalStar.GlueChainEnergySupport

open ListOps

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

/-- Primitive Ω-energy along the *actual transported edges* of a certified
local assembly decomposes into the transported energies of its blocks.
The GlueChain witness is explicit and supplies all compatibility data. -/
theorem glueChain_omega_energy_additive (axis : Child b)
    {T : LocalStar.FTree b} {parts : List (LocalStar.FTree b)}
    (h : LocalStar.FTree.GlueChain T parts)
    (U : OmegaNode axis.idx → QStar) :
    omegaEnergyOn axis.idx U (omegaFiniteTreeEdges axis T) =
      LocalStar.sumL parts
        (fun A => omegaEnergyOn axis.idx U (omegaFiniteTreeEdges axis A)) := by
  rw [finiteTree_energy_eq_omega axis T U]
  rw [LocalStar.FTree.glueChain_energy h
    (fun w => U (wordToOmega axis w))]
  exact LocalStar.sumL_congr
    (fun A _ => (finiteTree_energy_eq_omega axis A U).symm)

/-- If two certified assemblies have exactly the same input blocks,
possibly in a different order, their transported finite-edge energies agree. -/
theorem glueChain_omega_energy_reassembly (axis : Child b)
    {T S : LocalStar.FTree b}
    {parts other : List (LocalStar.FTree b)}
    (hT : LocalStar.FTree.GlueChain T parts)
    (hS : LocalStar.FTree.GlueChain S other)
    (same : ∀ A : LocalStar.FTree b, InL A parts ↔ InL A other)
    (U : OmegaNode axis.idx → QStar) :
    omegaEnergyOn axis.idx U (omegaFiniteTreeEdges axis T) =
      omegaEnergyOn axis.idx U (omegaFiniteTreeEdges axis S) := by
  rw [finiteTree_energy_eq_omega axis T U]
  rw [finiteTree_energy_eq_omega axis S U]
  exact LocalStar.FTree.glueChain_same_blocks_energy hT hS same
    (fun w => U (wordToOmega axis w))

/-- The energy bridge is invariant under replacing an Ω-voltage by another
that agrees on the embedded vertices of each certified input block. -/
theorem glueChain_omega_energy_vertex_congr (axis : Child b)
    {T : LocalStar.FTree b} {parts : List (LocalStar.FTree b)}
    (h : LocalStar.FTree.GlueChain T parts)
    (U V : OmegaNode axis.idx → QStar)
    (agree : ∀ A : LocalStar.FTree b, InL A parts →
       ∀ w : Word (Child b), InL w A.verts →
         U (wordToOmega axis w) = V (wordToOmega axis w)) :
    omegaEnergyOn axis.idx U (omegaFiniteTreeEdges axis T) =
      omegaEnergyOn axis.idx V (omegaFiniteTreeEdges axis T) := by
  rw [finiteTree_energy_eq_omega axis T U]
  rw [finiteTree_energy_eq_omega axis T V]
  exact LocalStar.FTree.glueChain_energy_from_block_voltages h
    (fun w => U (wordToOmega axis w))
    (fun w => V (wordToOmega axis w)) agree

end LocalGlobalBridge
