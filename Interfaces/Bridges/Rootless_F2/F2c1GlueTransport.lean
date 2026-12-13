import Rootless_F2.F2b4ResponseTransport
import LocalStar.TreeCompose

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

theorem glueData_no_common_edge {T T₁ T₂ : FTree b}
    (G : FTree.GlueData T T₁ T₂) (e : Word.Edge (Child b))
    (h₁p : InL e.parent T₁.verts) (h₁c : InL e.child T₁.verts)
    (h₂p : InL e.parent T₂.verts) (h₂c : InL e.child T₂.verts) : False := by
  have h₁ : InL e T₁.edges := (FTree.mem_edges_iff T₁ e).mpr ⟨h₁p, h₁c⟩
  have h₂ : InL e T₂.edges := (FTree.mem_edges_iff T₂ e).mpr ⟨h₂p, h₂c⟩
  exact G.edges_disj e h₁ h₂

theorem liftFTreeSucc_GlueData {T T₁ T₂ : FTree b}
    (G : FTree.GlueData T T₁ T₂) :
    FTree.GlueData (liftFTreeSucc T) (liftFTreeSucc T₁) (liftFTreeSucc T₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨u, hu, eq⟩ := inL_mapL_inv hz
      cases (G.verts_iff u).mp hu with
      | inl h₁ =>
        apply Or.inl
        rw [eq]
        exact inL_mapL ArityEmbedding.wordSucc h₁
      | inr h₂ =>
        apply Or.inr
        rw [eq]
        exact inL_mapL ArityEmbedding.wordSucc h₂
    · intro hz
      cases hz with
      | inl h₁ =>
        obtain ⟨u, hu, eq⟩ := inL_mapL_inv h₁
        rw [eq]
        exact inL_mapL ArityEmbedding.wordSucc ((G.verts_iff u).mpr (Or.inl hu))
      | inr h₂ =>
        obtain ⟨u, hu, eq⟩ := inL_mapL_inv h₂
        rw [eq]
        exact inL_mapL ArityEmbedding.wordSucc ((G.verts_iff u).mpr (Or.inr hu))
  · intro e
    constructor
    · intro he
      obtain ⟨e₀, he₀, eq⟩ := liftFTreeSucc_edges_no_new T e he
      rw [← eq]
      cases (G.edges_iff e₀).mp he₀ with
      | inl h₁ =>
        exact Or.inl ((liftFTreeSucc_edge_iff T₁ e₀).mpr h₁)
      | inr h₂ =>
        exact Or.inr ((liftFTreeSucc_edge_iff T₂ e₀).mpr h₂)
    · intro he
      cases he with
      | inl h₁ =>
        obtain ⟨e₀, he₀, eq⟩ := liftFTreeSucc_edges_no_new T₁ e h₁
        rw [← eq]
        exact (liftFTreeSucc_edge_iff T e₀).mpr ((G.edges_iff e₀).mpr (Or.inl he₀))
      | inr h₂ =>
        obtain ⟨e₀, he₀, eq⟩ := liftFTreeSucc_edges_no_new T₂ e h₂
        rw [← eq]
        exact (liftFTreeSucc_edge_iff T e₀).mpr ((G.edges_iff e₀).mpr (Or.inr he₀))
  · intro e he₁ he₂
    obtain ⟨e₀, he₀, eq⟩ := liftFTreeSucc_edges_no_new T₁ e he₁
    have hh₂ : InL (ArityEmbedding.edgeSucc e₀) (liftFTreeSucc T₂).edges := by
      rw [eq]
      exact he₂
    exact (G.edges_disj e₀ he₀) ((liftFTreeSucc_edge_iff T₂ e₀).mp hh₂)

theorem liftFTreeSucc_glue_interface {T T₁ T₂ : FTree b}
    (_G : FTree.GlueData T T₁ T₂) (B : Ground.Terminals b)
    (hX : ∀ u, InL u T₁.verts → InL u T₂.verts → B.memB u = true)
    (z : Word (Child (TreeN.succ b)))
    (hz₁ : InL z (liftFTreeSucc T₁).verts)
    (hz₂ : InL z (liftFTreeSucc T₂).verts) :
    (liftTerminalsSucc B).memB z = true := by
  obtain ⟨u, hu₁, eq⟩ := inL_mapL_inv hz₁
  have hu₂ : InL u T₂.verts := by
    apply (liftFTreeSucc_mem_iff T₂ u).mp
    rw [← eq]
    exact hz₂
  rw [eq]
  exact (liftTerminalsSucc_memB_iff B u).mpr (hX u hu₁ hu₂)

theorem liftFTreeSucc_glue_dtnMat {T T₁ T₂ : FTree b}
    (G : FTree.GlueData T T₁ T₂) (B : Ground.Terminals b)
    (hX : ∀ u, InL u T₁.verts → InL u T₂.verts → B.memB u = true)
    (hB₁ : FTree.BNonempty T₁ B.memB)
    (hB₂ : FTree.BNonempty T₂ B.memB)
    (x y : Word (Child b)) :
    FTree.dtnMat (liftFTreeSucc T) (liftTerminalsSucc B).memB
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.dtnMat T₁ B.memB x y + FTree.dtnMat T₂ B.memB x y := by
  calc
    FTree.dtnMat (liftFTreeSucc T) (liftTerminalsSucc B).memB
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.dtnMat (liftFTreeSucc T₁) (liftTerminalsSucc B).memB
          (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) +
        FTree.dtnMat (liftFTreeSucc T₂) (liftTerminalsSucc B).memB
          (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) :=
        FTree.dtnMat_glue (liftFTreeSucc_GlueData G)
          (liftFTreeSucc_glue_interface G B hX)
          (liftFTreeSucc_BNonempty T₁ B hB₁)
          (liftFTreeSucc_BNonempty T₂ B hB₂)
          (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y)
    _ = FTree.dtnMat T₁ B.memB x y + FTree.dtnMat T₂ B.memB x y := by
      rw [liftFTreeSucc_dtnMat_schedule T₁ B hB₁
            (interiorSchedule_valid T₁ B) x y,
          liftFTreeSucc_dtnMat_schedule T₂ B hB₂
            (interiorSchedule_valid T₂ B) x y]

end Rootless
end LocalStar

