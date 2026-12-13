import LocalGlobalBridge.WordConeEmbedding
import LocalStar.GlueChainOwnership

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

/-- An actual finite-tree primitive edge, with both endpoints embedded
in the chosen Ω-forward cone. This is not an effective response edge. -/
def finiteTreeEdgeImage (axis : Child b) (T : LocalStar.FTree b)
    (v w : OmegaNode axis.idx) : Prop :=
  ∃ e : Word.Edge (Child b),
    ListOps.InL e T.edges ∧ wordToOmega axis e.parent = v ∧
      wordToOmega axis e.child = w

/-- An embedded primitive edge is always an edge of the ambient Ω-tree. -/
theorem finiteTreeEdgeImage_ambient (axis : Child b)
    (T : LocalStar.FTree b) (v w : OmegaNode axis.idx)
    (h : finiteTreeEdgeImage axis T v w) : omegaEdge axis v w := by
  obtain ⟨e, he, hv, hw⟩ := h
  rw [← hv, ← hw]
  exact finiteTreeEdge_to_omegaEdge axis T e he

/-- An assembled tree's image vertices are precisely the union of the
images of its certified input blocks. The local assembly is not inferred
from Ω; it is supplied by the independent GlueChain proof. -/
theorem glueChain_vertex_image_iff (axis : Child b)
    {T : LocalStar.FTree b} {parts : List (LocalStar.FTree b)}
    (h : LocalStar.FTree.GlueChain T parts)
    (v : OmegaNode axis.idx) :
    finiteTreeVertexImage axis T v ↔
      ∃ A : LocalStar.FTree b,
        ListOps.InL A parts ∧ finiteTreeVertexImage axis A v := by
  constructor
  · intro hv
    obtain ⟨x, hx, he⟩ := hv
    obtain ⟨A, hA, hAx⟩ := (LocalStar.FTree.glueChain_vertices h x).mp hx
    exact ⟨A, hA, x, hAx, he⟩
  · intro hv
    obtain ⟨A, hA, x, hAx, he⟩ := hv
    exact ⟨x, (LocalStar.FTree.glueChain_vertices h x).mpr
      ⟨A, hA, hAx⟩, he⟩

/-- The primitive edge image of a certified local assembly is exactly the
union of the images of all its constituent blocks. -/
theorem glueChain_edge_image_iff (axis : Child b)
    {T : LocalStar.FTree b} {parts : List (LocalStar.FTree b)}
    (h : LocalStar.FTree.GlueChain T parts)
    (v w : OmegaNode axis.idx) :
    finiteTreeEdgeImage axis T v w ↔
      ∃ A : LocalStar.FTree b,
        ListOps.InL A parts ∧ finiteTreeEdgeImage axis A v w := by
  constructor
  · intro he
    obtain ⟨e, heT, hv, hw⟩ := he
    obtain ⟨A, hA, heA⟩ := (LocalStar.FTree.glueChain_edges h e).mp heT
    exact ⟨A, hA, e, heA, hv, hw⟩
  · intro he
    obtain ⟨A, hA, e, heA, hv, hw⟩ := he
    exact ⟨e, (LocalStar.FTree.glueChain_edges h e).mpr
      ⟨A, hA, heA⟩, hv, hw⟩

/-- The images of distinct constituent blocks cannot share an Ω-edge.
The statement uses the injectivity of the *specific* word-cone map;
no inverse from all of Ω and no response comparison is assumed. -/
theorem glueChain_edge_image_owner_unique (axis : Child b)
    {T : LocalStar.FTree b} {parts : List (LocalStar.FTree b)}
    (h : LocalStar.FTree.GlueChain T parts)
    (A B : LocalStar.FTree b)
    (hA : ListOps.InL A parts) (hB : ListOps.InL B parts)
    (v w : OmegaNode axis.idx)
    (heA : finiteTreeEdgeImage axis A v w)
    (heB : finiteTreeEdgeImage axis B v w) : A = B := by
  obtain ⟨e, hea, hpa, hca⟩ := heA
  obtain ⟨f, hef, hpb, hcb⟩ := heB
  have hc : e.child = f.child :=
    wordToOmega_injective axis (hca.trans hcb.symm)
  have he : e = f := Word.Edge.eq_of_child hc
  cases he
  exact LocalStar.FTree.glueChain_edge_owner_unique h A B hA hB e hea hef

end LocalGlobalBridge
