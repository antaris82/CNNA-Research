import LocalStar.GlueChainReassemblyInvariance

open ListOps

namespace LocalStar
namespace FTree

variable {b : TreeN}

/-- Two independently certified assemblies have the same vertex support
when their input *block membership* coincides. Their lists need not be
identical or similarly ordered; no arbitrary assembly is postulated. -/
theorem glueChain_same_block_support_vertices
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    (x : Word (Child b)) :
    InL x T.verts ↔ InL x S.verts := by
  constructor
  · intro hx
    obtain ⟨A, hA, hAx⟩ := (glueChain_vertices hT x).mp hx
    exact (glueChain_vertices hS x).mpr ⟨A, (same A).mp hA, hAx⟩
  · intro hx
    obtain ⟨A, hA, hAx⟩ := (glueChain_vertices hS x).mp hx
    exact (glueChain_vertices hT x).mpr ⟨A, (same A).mpr hA, hAx⟩

/-- The same block-membership hypothesis determines the primitive edge
support of an assembly independently of the gluing order. -/
theorem glueChain_same_block_support_edges
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    (e : Word.Edge (Child b)) :
    InL e T.edges ↔ InL e S.edges := by
  constructor
  · intro he
    obtain ⟨A, hA, heA⟩ := (glueChain_edges hT e).mp he
    exact (glueChain_edges hS e).mpr ⟨A, (same A).mp hA, heA⟩
  · intro he
    obtain ⟨A, hA, heA⟩ := (glueChain_edges hS e).mp he
    exact (glueChain_edges hT e).mpr ⟨A, (same A).mpr hA, heA⟩

/-- Even across different certified assembly orders, an edge cannot be
attributed to two distinct input blocks. -/
theorem glueChain_same_block_support_owner
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (_hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    (A B : FTree b) (hA : InL A parts) (hB : InL B other)
    (e : Word.Edge (Child b))
    (heA : InL e A.edges) (heB : InL e B.edges) : A = B :=
  glueChain_edge_owner_unique hT A B hA ((same B).mpr hB) e heA heB

end FTree
end LocalStar
