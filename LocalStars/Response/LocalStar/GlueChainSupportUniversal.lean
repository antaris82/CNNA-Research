import LocalStar.GlueChainBlockSupport

namespace LocalStar
namespace FTree

variable {b : TreeN}

theorem glueChain_vertex_support_least
    {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts) (P : Word (Child b) → Prop) :
    (∀ x : Word (Child b), ListOps.InL x T.verts → P x) ↔
    (∀ A : FTree b, ListOps.InL A parts →
        ∀ x : Word (Child b), ListOps.InL x A.verts → P x) := by
    constructor
    · intro hT A hA x hx
      apply hT x
      exact (glueChain_vertices h x).mpr ⟨A, hA, hx⟩
    · intro hparts x hx
      obtain ⟨A, hA, hAx⟩ := (glueChain_vertices h x).mp hx
      exact hparts A hA x hAx

theorem glueChain_edge_support_least
    {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts) (P : Word.Edge (Child b) → Prop) :
    (∀ e : Word.Edge (Child b), ListOps.InL e T.edges → P e) ↔
    (∀ A : FTree b, ListOps.InL A parts →
        ∀ e : Word.Edge (Child b), ListOps.InL e A.edges → P e) := by
    constructor
    · intro hT A hA e he
      apply hT e
      exact (glueChain_edges h e).mpr ⟨A, hA, he⟩
    · intro hparts e he
      obtain ⟨A, hA, hAe⟩ := (glueChain_edges h e).mp he
      exact hparts A hA e hAe

end FTree
end LocalStar
