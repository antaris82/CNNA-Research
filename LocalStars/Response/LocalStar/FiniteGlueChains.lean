import LocalStar.ThreeBlockAssembly

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace FTree

variable {b : TreeN}

/-- Evidence of a *particular* iterated local assembly. No global tree,
existence of assemblies, or canonical ordering is assumed. -/
inductive GlueChain : FTree b → List (FTree b) → Prop where
  | one (T : FTree b) : GlueChain T [T]
  | extend {T S A : FTree b} {parts : List (FTree b)}
      (h : GlueChain S parts) (g : GlueData T S A) :
      GlueChain T (appL parts [A])

/-- Energy of every certified finite assembly is the sum of the
primitive edge energies of all of its constituent blocks. -/
theorem glueChain_energy {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts) (U : Word (Child b) → QStar) :
    energyT T U = sumL parts (fun A => energyT A U) := by
  induction h with
  | one T =>
      change energyT T U = energyT T U + 𝟘
      exact (add_zero _).symm
  | extend h g ih =>
      rw [energyT_glue g, ih, sumL_appL]
      simp only [sumL, add_zero]

/-- The same arbitrary-length decomposition holds for the actual finite
Kirchhoff/Laplace matrix, not merely for a formal energy expression. -/
theorem glueChain_laplacian {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts) (x y : Word (Child b)) :
    lapT T x y = sumL parts (fun A => lapT A x y) := by
  induction h with
  | one T =>
      change lapT T x y = lapT T x y + 𝟘
      exact (add_zero _).symm
  | extend h g ih =>
      rw [lapT_glue g, ih, sumL_appL]
      simp only [sumL, add_zero]

/-- Every vertex of an assembled block was supplied by some concrete input
block. This does not assume a canonical global assembly. -/
theorem glueChain_vertices {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts) :
    ∀ x : Word (Child b), InL x T.verts ↔
      ∃ A : FTree b, InL A parts ∧ InL x A.verts := by
  induction h with
  | one T =>
      intro x
      constructor
      · intro hx
        exact ⟨T, Or.inl rfl, hx⟩
      · intro hx
        obtain ⟨A, hA, hAx⟩ := hx
        cases hA with
        | inl he =>
            cases he
            exact hAx
        | inr hfalse => exact hfalse.elim
  | extend h g ih =>
      intro x
      constructor
      · intro hx
        cases (g.verts_iff x).mp hx with
        | inl hs =>
            obtain ⟨A, ha, hax⟩ := (ih x).mp hs
            exact ⟨A, inL_appL_left _ ha, hax⟩
        | inr ha =>
            exact ⟨_, inL_appL_right _ (Or.inl rfl), ha⟩
      · intro hx
        obtain ⟨A, ha, hax⟩ := hx
        cases inL_appL_cases _ _ ha with
        | inl hs =>
            exact (g.verts_iff x).mpr (Or.inl ((ih x).mpr ⟨A, hs, hax⟩))
        | inr hr =>
            cases hr with
            | inl he =>
                cases he
                exact (g.verts_iff x).mpr (Or.inr hax)
            | inr hf => exact hf.elim

/-- Edge coverage of every finite certified composition. -/
theorem glueChain_edges {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts) :
    ∀ e : Word.Edge (Child b), InL e T.edges ↔
      ∃ A : FTree b, InL A parts ∧ InL e A.edges := by
  induction h with
  | one T =>
      intro e
      constructor
      · intro he
        exact ⟨T, Or.inl rfl, he⟩
      · intro he
        obtain ⟨A, hA, hAe⟩ := he
        cases hA with
        | inl h =>
            cases h
            exact hAe
        | inr hf => exact hf.elim
  | extend h g ih =>
      intro e
      constructor
      · intro he
        cases (g.edges_iff e).mp he with
        | inl hs =>
            obtain ⟨A, ha, hAe⟩ := (ih e).mp hs
            exact ⟨A, inL_appL_left _ ha, hAe⟩
        | inr ha =>
            exact ⟨_, inL_appL_right _ (Or.inl rfl), ha⟩
      · intro he
        obtain ⟨A, ha, hAe⟩ := he
        cases inL_appL_cases _ _ ha with
        | inl hs =>
            exact (g.edges_iff e).mpr (Or.inl ((ih e).mpr ⟨A, hs, hAe⟩))
        | inr hr =>
            cases hr with
            | inl h =>
                cases h
                exact (g.edges_iff e).mpr (Or.inr hAe)
            | inr hf => exact hf.elim

end FTree
end LocalStar
