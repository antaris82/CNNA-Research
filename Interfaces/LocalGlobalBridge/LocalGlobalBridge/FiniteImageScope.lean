import LocalGlobalBridge.FiniteImageReflection
import Rootless_Global.G0oFiniteSliceStrictGrowth

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

/-- The concrete local word-cone embedding is not surjective onto the
 ambient homogeneous Ω-graph: an extra primitive direction lies outside
 every fixed finite-arity slice. -/
theorem wordToOmega_not_surjective (axis : Child b) :
    ¬ Function.Surjective (wordToOmega axis) := by
  intro hsurj
  obtain ⟨w, hw⟩ := hsurj
    (omegaStep axis.idx (OmegaNode.spine TreeZ.zeroZ) b)
  have hin : InFiniteSlice axis
      (omegaStep axis.idx (OmegaNode.spine TreeZ.zeroZ) b) := by
    have hword := wordToOmega_in_finiteSlice axis w
    rw [hw] at hword
    exact hword
  exact finiteSlice_not_all axis TreeZ.zeroZ hin

/-- Blockwise vertex membership can be recovered from the Ω-image
 when the local gluing chain is supplied as an independent witness. -/
theorem glueChain_image_vertex_reflection (axis : Child b)
    {T : LocalStar.FTree b} {parts : List (LocalStar.FTree b)}
    (h : LocalStar.FTree.GlueChain T parts)
    (p : Word (Child b)) :
    finiteTreeVertexImage axis T (wordToOmega axis p) ↔
      ∃ A : LocalStar.FTree b,
        ListOps.InL A parts ∧ ListOps.InL p A.verts := by
  exact (finiteTreeVertexImage_word_iff axis T p).trans
    (LocalStar.FTree.glueChain_vertices h p)

/-- Recover the precise input-block coverage of an Ω-image edge. -/
theorem glueChain_image_edge_reflection (axis : Child b)
    {T : LocalStar.FTree b} {parts : List (LocalStar.FTree b)}
    (h : LocalStar.FTree.GlueChain T parts)
    (e : Word.Edge (Child b)) :
    finiteTreeEdgeImage axis T
        (wordToOmega axis e.parent) (wordToOmega axis e.child) ↔
      ∃ A : LocalStar.FTree b,
        ListOps.InL A parts ∧ ListOps.InL e A.edges := by
  exact (finiteTreeEdgeImage_word_iff axis T e).trans
    (LocalStar.FTree.glueChain_edges h e)

end LocalGlobalBridge
