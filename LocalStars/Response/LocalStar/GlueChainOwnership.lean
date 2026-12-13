import LocalStar.FiniteGlueChains

open ListOps

namespace LocalStar
namespace FTree

variable {b : TreeN}

/-- Every edge of a constituent block is an edge of the assembled block.
Only the concrete certified `GlueChain` is used. -/
theorem glueChain_block_edge_sub {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts) (A : FTree b) (hA : InL A parts)
    (e : Word.Edge (Child b)) (he : InL e A.edges) :
    InL e T.edges :=
  (glueChain_edges h e).mpr ⟨A, hA, he⟩

/-- The same support inclusion holds for vertices. Vertices, unlike edges,
may legitimately belong to several blocks at a glued interface. -/
theorem glueChain_block_vertex_sub {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts) (A : FTree b) (hA : InL A parts)
    (x : Word (Child b)) (hx : InL x A.verts) :
    InL x T.verts :=
  (glueChain_vertices h x).mpr ⟨A, hA, hx⟩

/-- Two blocks that contain the same primitive edge must be the same
input block. This is stronger than mere coverage and follows from the
edge-disjointness field of each certified gluing step. -/
theorem glueChain_edge_owner_unique {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts) :
    ∀ A B : FTree b, InL A parts → InL B parts →
      ∀ e : Word.Edge (Child b),
        InL e A.edges → InL e B.edges → A = B := by
  induction h with
  | one T =>
      intro A B hA hB e heA heB
      cases hA with
      | inl eqA =>
          cases hB with
          | inl eqB =>
              cases eqA
              cases eqB
              rfl
          | inr hf => exact hf.elim
      | inr hf => exact hf.elim
  | extend h g ih =>
      intro A B hA hB e heA heB
      have ha := inL_appL_cases _ _ hA
      have hb := inL_appL_cases _ _ hB
      cases ha with
      | inl haOld =>
          cases hb with
          | inl hbOld =>
              exact ih A B haOld hbOld e heA heB
          | inr hbNew =>
              cases hbNew with
              | inl eqB =>
                  cases eqB
                  have hs := (glueChain_edges h e).mpr ⟨A, haOld, heA⟩
                  exact False.elim (g.edges_disj e hs heB)
              | inr hf => exact hf.elim
      | inr haNew =>
          cases haNew with
          | inl eqA =>
              cases eqA
              cases hb with
              | inl hbOld =>
                  have hs := (glueChain_edges h e).mpr ⟨B, hbOld, heB⟩
                  exact False.elim (g.edges_disj e hs heA)
              | inr hbNew =>
                  cases hbNew with
                  | inl eqB =>
                      cases eqB
                      rfl
                  | inr hf => exact hf.elim
          | inr hf => exact hf.elim

/-- Each primitive edge of the assembly has a uniquely determined
constituent block, although the assembled tree need not have a canonical
ordering of blocks. -/
theorem glueChain_edge_exactly_one_block {T : FTree b}
    {parts : List (FTree b)} (h : GlueChain T parts)
    (e : Word.Edge (Child b)) (he : InL e T.edges) :
    ∃ A : FTree b, (InL A parts ∧ InL e A.edges) ∧
      ∀ B : FTree b, InL B parts → InL e B.edges → B = A := by
  obtain ⟨A, hA, heA⟩ := (glueChain_edges h e).mp he
  refine ⟨A, ⟨hA, heA⟩, ?_⟩
  intro B hB heB
  exact glueChain_edge_owner_unique h B A hB hA e heB heA

end FTree
end LocalStar
