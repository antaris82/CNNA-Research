import LocalGlobalBridge.ConePredicateTransport
import LocalGlobalBridge.GlueChainImageReassembly
import LocalStar.GlueChainSupportUniversal

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

theorem glueChain_image_vertex_support_least (axis : Child b)
    {T : LocalStar.FTree b} {parts : List (LocalStar.FTree b)}
    (h : LocalStar.FTree.GlueChain T parts)
    (P : OmegaNode axis.idx → Prop) :
    (∀ v : OmegaNode axis.idx, finiteTreeVertexImage axis T v → P v) ↔
    (∀ A : LocalStar.FTree b, ListOps.InL A parts →
      ∀ v : OmegaNode axis.idx, finiteTreeVertexImage axis A v → P v) := by
    constructor
    · intro hT A hA v hv
      apply hT v
      exact (glueChain_vertex_image_iff axis h v).mpr ⟨A, hA, hv⟩
    · intro hparts v hv
      obtain ⟨A, hA, hAv⟩ := (glueChain_vertex_image_iff axis h v).mp hv
      exact hparts A hA v hAv

theorem glueChain_image_edge_support_least (axis : Child b)
    {T : LocalStar.FTree b} {parts : List (LocalStar.FTree b)}
    (h : LocalStar.FTree.GlueChain T parts)
    (P : OmegaNode axis.idx → OmegaNode axis.idx → Prop) :
    (∀ v w : OmegaNode axis.idx, finiteTreeEdgeImage axis T v w → P v w) ↔
    (∀ A : LocalStar.FTree b, ListOps.InL A parts →
      ∀ v w : OmegaNode axis.idx,
        finiteTreeEdgeImage axis A v w → P v w) := by
    constructor
    · intro hT A hA v w he
      apply hT v w
      exact (glueChain_edge_image_iff axis h v w).mpr ⟨A, hA, he⟩
    · intro hparts v w he
      obtain ⟨A, hA, hAe⟩ := (glueChain_edge_image_iff axis h v w).mp he
      exact hparts A hA v w hAe

end LocalGlobalBridge
