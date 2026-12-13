import LocalStar.TreeCompose

open ListOps

namespace LocalStar
namespace FTree

variable {b : TreeN}

theorem glue_swap {T A B : FTree b} (g : GlueData T A B) :
    GlueData T B A := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      cases (g.verts_iff x).mp hx with
      | inl hA => exact Or.inr hA
      | inr hB => exact Or.inl hB
    · intro hx
      cases hx with
      | inl hB => exact (g.verts_iff x).mpr (Or.inr hB)
      | inr hA => exact (g.verts_iff x).mpr (Or.inl hA)
  · intro e
    constructor
    · intro he
      cases (g.edges_iff e).mp he with
      | inl hA => exact Or.inr hA
      | inr hB => exact Or.inl hB
    · intro he
      cases he with
      | inl hB => exact (g.edges_iff e).mpr (Or.inr hB)
      | inr hA => exact (g.edges_iff e).mpr (Or.inl hA)
  · intro e hB hA
    exact (g.edges_disj e hA) hB

theorem three_block_vertices {T TAB A B C : FTree b}
    (gAB : GlueData TAB A B) (gABC : GlueData T TAB C)
    (x : Word (Child b)) :
    InL x T.verts ↔ InL x A.verts ∨ InL x B.verts ∨ InL x C.verts := by
  constructor
  · intro hx
    cases (gABC.verts_iff x).mp hx with
    | inl hAB =>
        cases (gAB.verts_iff x).mp hAB with
        | inl hA => exact Or.inl hA
        | inr hB => exact Or.inr (Or.inl hB)
    | inr hC => exact Or.inr (Or.inr hC)
  · intro hx
    cases hx with
    | inl hA =>
        exact (gABC.verts_iff x).mpr
          (Or.inl ((gAB.verts_iff x).mpr (Or.inl hA)))
    | inr hBC =>
        cases hBC with
        | inl hB =>
            exact (gABC.verts_iff x).mpr
              (Or.inl ((gAB.verts_iff x).mpr (Or.inr hB)))
        | inr hC => exact (gABC.verts_iff x).mpr (Or.inr hC)

theorem three_block_edges {T TAB A B C : FTree b}
    (gAB : GlueData TAB A B) (gABC : GlueData T TAB C)
    (e : Word.Edge (Child b)) :
    InL e T.edges ↔ InL e A.edges ∨ InL e B.edges ∨ InL e C.edges := by
  constructor
  · intro he
    cases (gABC.edges_iff e).mp he with
    | inl hAB =>
        cases (gAB.edges_iff e).mp hAB with
        | inl hA => exact Or.inl hA
        | inr hB => exact Or.inr (Or.inl hB)
    | inr hC => exact Or.inr (Or.inr hC)
  · intro he
    cases he with
    | inl hA =>
        exact (gABC.edges_iff e).mpr
          (Or.inl ((gAB.edges_iff e).mpr (Or.inl hA)))
    | inr hBC =>
        cases hBC with
        | inl hB =>
            exact (gABC.edges_iff e).mpr
              (Or.inl ((gAB.edges_iff e).mpr (Or.inr hB)))
        | inr hC => exact (gABC.edges_iff e).mpr (Or.inr hC)

theorem three_block_energy {T TAB A B C : FTree b}
    (gAB : GlueData TAB A B) (gABC : GlueData T TAB C)
    (U : Word (Child b) → QStar) :
    energyT T U = (energyT A U + energyT B U) + energyT C U := by
  rw [energyT_glue gABC, energyT_glue gAB]

theorem three_block_laplacian {T TAB A B C : FTree b}
    (gAB : GlueData TAB A B) (gABC : GlueData T TAB C)
    (x y : Word (Child b)) :
    lapT T x y = (lapT A x y + lapT B x y) + lapT C x y := by
  rw [lapT_glue gABC, lapT_glue gAB]

theorem three_block_edges_disjoint {T TAB A B C : FTree b}
    (gAB : GlueData TAB A B) (gABC : GlueData T TAB C) :
    (∀ e, InL e A.edges → ¬ InL e B.edges) ∧
    (∀ e, InL e A.edges → ¬ InL e C.edges) ∧
    (∀ e, InL e B.edges → ¬ InL e C.edges) := by
  refine ⟨gAB.edges_disj, ?_, ?_⟩
  · intro e heA
    exact gABC.edges_disj e ((gAB.edges_iff e).mpr (Or.inl heA))
  · intro e heB
    exact gABC.edges_disj e ((gAB.edges_iff e).mpr (Or.inr heB))

end FTree
end LocalStar
