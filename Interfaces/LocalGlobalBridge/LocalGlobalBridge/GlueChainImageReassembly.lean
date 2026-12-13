import LocalGlobalBridge.ForwardConeImage
import LocalStar.GlueChainBlockSupport

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

/-- All image vertices of a finite local tree lie in the independently
constructed Ω-forward cone, not just in the larger finite-arity slice. -/
theorem finiteTreeVertexImage_in_forwardCone (axis : Child b)
    (T : LocalStar.FTree b) (v : OmegaNode axis.idx)
    (hv : finiteTreeVertexImage axis T v) :
    FiniteForwardReach axis v := by
  obtain ⟨w, _, hw⟩ := hv
  exact (finiteForwardReach_iff_wordImage axis v).mpr ⟨w, hw⟩

/-- Certified assemblies from different lists with exactly the same
block membership have identical images of their primitive vertex supports. -/
theorem glueChain_same_block_image_vertices (axis : Child b)
    {T S : LocalStar.FTree b}
    {parts other : List (LocalStar.FTree b)}
    (hT : LocalStar.FTree.GlueChain T parts)
    (hS : LocalStar.FTree.GlueChain S other)
    (same : ∀ A : LocalStar.FTree b,
      ListOps.InL A parts ↔ ListOps.InL A other)
    (v : OmegaNode axis.idx) :
    finiteTreeVertexImage axis T v ↔ finiteTreeVertexImage axis S v := by
  constructor
  · rintro ⟨p, hp, hpe⟩
    exact ⟨p, (LocalStar.FTree.glueChain_same_block_support_vertices
      hT hS same p).mp hp, hpe⟩
  · rintro ⟨p, hp, hpe⟩
    exact ⟨p, (LocalStar.FTree.glueChain_same_block_support_vertices
      hT hS same p).mpr hp, hpe⟩

/-- The corresponding ambient Ω-edge images are likewise independent of
the assembly certificate and ordering when block membership is unchanged. -/
theorem glueChain_same_block_image_edges (axis : Child b)
    {T S : LocalStar.FTree b}
    {parts other : List (LocalStar.FTree b)}
    (hT : LocalStar.FTree.GlueChain T parts)
    (hS : LocalStar.FTree.GlueChain S other)
    (same : ∀ A : LocalStar.FTree b,
      ListOps.InL A parts ↔ ListOps.InL A other)
    (v w : OmegaNode axis.idx) :
    finiteTreeEdgeImage axis T v w ↔
      finiteTreeEdgeImage axis S v w := by
  constructor
  · rintro ⟨e, he, hp, hc⟩
    exact ⟨e, (LocalStar.FTree.glueChain_same_block_support_edges
      hT hS same e).mp he, hp, hc⟩
  · rintro ⟨e, he, hp, hc⟩
    exact ⟨e, (LocalStar.FTree.glueChain_same_block_support_edges
      hT hS same e).mpr he, hp, hc⟩

/-- Across two certified assemblies of the same block *set*, a primitive
Ω-image edge cannot have different owning input blocks. -/
theorem glueChain_image_owner_reassembly (axis : Child b)
    {T S : LocalStar.FTree b}
    {parts other : List (LocalStar.FTree b)}
    (hT : LocalStar.FTree.GlueChain T parts)
    (hS : LocalStar.FTree.GlueChain S other)
    (same : ∀ A : LocalStar.FTree b,
      ListOps.InL A parts ↔ ListOps.InL A other)
    (A B : LocalStar.FTree b)
    (hA : ListOps.InL A parts) (hB : ListOps.InL B other)
    (v w : OmegaNode axis.idx)
    (hEA : finiteTreeEdgeImage axis A v w)
    (hEB : finiteTreeEdgeImage axis B v w) : A = B := by
  obtain ⟨e, heA, _, hcA⟩ := hEA
  obtain ⟨f, heB, _, hcB⟩ := hEB
  have hc : e.child = f.child :=
    wordToOmega_injective axis (hcA.trans hcB.symm)
  have he : e = f := Word.Edge.eq_of_child hc
  cases he
  exact LocalStar.FTree.glueChain_same_block_support_owner
    hT hS same A B hA hB e heA heB

end LocalGlobalBridge
