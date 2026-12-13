import Rootless_Global.G0i2DirectedFiniteCharts
import Rootless_Global.G0h2bSuffixDtNTransport

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

theorem omegaSuffixFTree_GlueData (p : Word (Child b))
    {T T₁ T₂ : FTree b} (G : FTree.GlueData T T₁ T₂) :
    FTree.GlueData (omegaSuffixFTree p T)
      (omegaSuffixFTree p T₁) (omegaSuffixFTree p T₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨u, hu, eq⟩ := inL_mapL_inv hz
      cases (G.verts_iff u).mp hu with
      | inl h₁ =>
          apply Or.inl
          rw [eq]
          exact inL_mapL (omegaSuffix p) h₁
      | inr h₂ =>
          apply Or.inr
          rw [eq]
          exact inL_mapL (omegaSuffix p) h₂
    · intro hz
      cases hz with
      | inl h₁ =>
          obtain ⟨u, hu, eq⟩ := inL_mapL_inv h₁
          rw [eq]
          exact inL_mapL (omegaSuffix p) ((G.verts_iff u).mpr (Or.inl hu))
      | inr h₂ =>
          obtain ⟨u, hu, eq⟩ := inL_mapL_inv h₂
          rw [eq]
          exact inL_mapL (omegaSuffix p) ((G.verts_iff u).mpr (Or.inr hu))
  · intro e
    constructor
    · intro he
      obtain ⟨e₀, he₀, eq⟩ := omegaSuffixFTree_edges_no_new p T e he
      rw [← eq]
      cases (G.edges_iff e₀).mp he₀ with
      | inl h₁ =>
          exact Or.inl ((omegaSuffixFTree_edge_iff p T₁ e₀).mpr h₁)
      | inr h₂ =>
          exact Or.inr ((omegaSuffixFTree_edge_iff p T₂ e₀).mpr h₂)
    · intro he
      cases he with
      | inl h₁ =>
          obtain ⟨e₀, he₀, eq⟩ := omegaSuffixFTree_edges_no_new p T₁ e h₁
          rw [← eq]
          exact (omegaSuffixFTree_edge_iff p T e₀).mpr
            ((G.edges_iff e₀).mpr (Or.inl he₀))
      | inr h₂ =>
          obtain ⟨e₀, he₀, eq⟩ := omegaSuffixFTree_edges_no_new p T₂ e h₂
          rw [← eq]
          exact (omegaSuffixFTree_edge_iff p T e₀).mpr
            ((G.edges_iff e₀).mpr (Or.inr he₀))
  · intro e he₁ he₂
    obtain ⟨e₀, he₀, eq⟩ := omegaSuffixFTree_edges_no_new p T₁ e he₁
    have hh₂ : InL (omegaSuffixEdge p e₀) (omegaSuffixFTree p T₂).edges := by
      rw [eq]
      exact he₂
    exact (G.edges_disj e₀ he₀) ((omegaSuffixFTree_edge_iff p T₂ e₀).mp hh₂)

theorem omegaSuffixFTree_glue_lapT (p : Word (Child b))
    {T T₁ T₂ : FTree b} (G : FTree.GlueData T T₁ T₂)
    (x y : Word (Child b)) :
    FTree.lapT (omegaSuffixFTree p T) (omegaSuffix p x) (omegaSuffix p y) =
      FTree.lapT (omegaSuffixFTree p T₁) (omegaSuffix p x) (omegaSuffix p y) +
      FTree.lapT (omegaSuffixFTree p T₂) (omegaSuffix p x) (omegaSuffix p y) :=
  FTree.lapT_glue (omegaSuffixFTree_GlueData p G)
    (omegaSuffix p x) (omegaSuffix p y)

theorem omegaSuffixFTree_glue_trace (p : Word (Child b))
    {T T₁ T₂ : FTree b} (G : FTree.GlueData T T₁ T₂)
    (B : Ground.Terminals b)
    (hterm : ∀ u, InL u B.list → InL u T.verts)
    (x y : Word (Child b)) :
    FTree.GlueData (omegaSuffixFTree p T)
        (omegaSuffixFTree p T₁) (omegaSuffixFTree p T₂) ∧
      FTree.dtnMat (omegaSuffixFTree p T) (omegaSuffixTerminals B p).memB
          (omegaSuffix p x) (omegaSuffix p y) =
        FTree.freeResp B x y := by
  refine ⟨omegaSuffixFTree_GlueData p G, ?_⟩
  calc
    FTree.dtnMat (omegaSuffixFTree p T) (omegaSuffixTerminals B p).memB
        (omegaSuffix p x) (omegaSuffix p y) =
      FTree.dtnMat T B.memB x y := omegaSuffixFTree_dtnMat p T B hterm x y
    _ = FTree.freeResp B x y := FTree.dtnMat_eq_freeResp B hterm x y

variable {axis : Child b}

theorem omegaChart_shared_vertex_two_roles
    (C : OmegaFiniteResponseChart b axis)
    (w : Word (Child b)) (c d : Child b) :
    omegaChartVertex C (c :: w) =
        omegaStep axis.idx (omegaChartVertex C w) c.idx ∧
      omegaChartVertex C (d :: c :: w) =
        omegaStep axis.idx (omegaChartVertex C (c :: w)) d.idx :=
  ⟨omegaChartVertex_edge C w c, omegaChartVertex_edge C (c :: w) d⟩

def omegaTwoStarNeighborChart (axis : Child b) (origin : TreeZ)
    (w : Word (Child b)) (c : Child b) : OmegaFiniteResponseChart b axis where
  origin := origin
  terminals := nbrTerminals w c

theorem omegaTwoStarNeighbor_response (axis : Child b) (origin : TreeZ)
    (w : Word (Child b)) (c : Child b) (x y : UV b) :
    K3 c x y =
      omegaChartResponse (omegaTwoStarNeighborChart axis origin w c)
        (uembed w c x) (uembed w c y) := by
  change K3 c x y =
    FTree.freeResp (nbrTerminals w c) (uembed w c x) (uembed w c y)
  exact K3_eq_freeResp_all w c x y

theorem omegaChartResponse_glue
    (C : OmegaFiniteResponseChart b axis) {T T₁ T₂ : FTree b}
    (G : FTree.GlueData T T₁ T₂)
    (hterm : ∀ u, InL u C.terminals.list → InL u T.verts)
    (hI : ∃ z, InL z T₁.verts ∧ InL z T₂.verts)
    {l : List (Word (Child b))} (hnd : NodupL l)
    (hl : ∀ z, InL z l ↔
      (InL z T₁.verts ∧ InL z T₂.verts ∧ C.terminals.memB z = false))
    (x y : Word (Child b)) :
    FTree.schurSeq
      (fun u w =>
        FTree.dtnMat T₁ (FTree.addL C.terminals.memB l) u w +
        FTree.dtnMat T₂ (FTree.addL C.terminals.memB l) u w)
      l x y = omegaChartResponse C x y := by
  have hB : FTree.BNonempty T C.terminals.memB := by
    obtain ⟨u, hu⟩ := C.terminals.nonempty
    exact ⟨u, hterm u hu, LocalStar.memB_true hu⟩
  calc
    FTree.schurSeq
        (fun u w =>
          FTree.dtnMat T₁ (FTree.addL C.terminals.memB l) u w +
          FTree.dtnMat T₂ (FTree.addL C.terminals.memB l) u w)
        l x y =
      FTree.dtnMat T C.terminals.memB x y :=
        FTree.glue_reduce G hB hI hnd hl x y
    _ = omegaChartResponse C x y := omegaChartResponse_trace C T hterm x y

theorem omegaChartResponse_glue_schur
    (C : OmegaFiniteResponseChart b axis) {T T₁ T₂ : FTree b}
    (G : FTree.GlueData T T₁ T₂)
    (hterm : ∀ u, InL u C.terminals.list → InL u T.verts)
    (hI : ∃ z, InL z T₁.verts ∧ InL z T₂.verts)
    {l : List (Word (Child b))} (hnd : NodupL l)
    (hl : ∀ z, InL z l ↔
      (InL z T₁.verts ∧ InL z T₂.verts ∧ C.terminals.memB z = false))
    {l₁ l₂ l₀ : List (Word (Child b))}
    (h₁ : FTree.ValidSchedule T₁ (FTree.addL C.terminals.memB l) l₁)
    (h₂ : FTree.ValidSchedule T₂ (FTree.addL C.terminals.memB l) l₂)
    (h₀ : FTree.ValidSchedule T C.terminals.memB l₀)
    (x y : Word (Child b)) :
    FTree.schurSeq
      (fun u w =>
        FTree.schurSeq T₁.lapT l₁ u w +
        FTree.schurSeq T₂.lapT l₂ u w)
      l x y = omegaChartResponse C x y := by
  have hB : FTree.BNonempty T C.terminals.memB := by
    obtain ⟨u, hu⟩ := C.terminals.nonempty
    exact ⟨u, hterm u hu, LocalStar.memB_true hu⟩
  calc
    FTree.schurSeq
        (fun u w =>
          FTree.schurSeq T₁.lapT l₁ u w +
          FTree.schurSeq T₂.lapT l₂ u w)
        l x y =
      FTree.schurSeq T.lapT l₀ x y :=
        FTree.glue_reduce_schur G hB hI hnd hl h₁ h₂ h₀ x y
    _ = FTree.dtnMat T C.terminals.memB x y :=
      FTree.schur_eq_dtn T hB h₀ x y
    _ = omegaChartResponse C x y := omegaChartResponse_trace C T hterm x y

theorem omegaChartResponse_glue_origin_independent
    (C D : OmegaFiniteResponseChart b axis) {T T₁ T₂ : FTree b}
    (G : FTree.GlueData T T₁ T₂)
    (hterm : ∀ u, InL u C.terminals.list → InL u T.verts)
    (hI : ∃ z, InL z T₁.verts ∧ InL z T₂.verts)
    {l : List (Word (Child b))} (hnd : NodupL l)
    (hl : ∀ z, InL z l ↔
      (InL z T₁.verts ∧ InL z T₂.verts ∧ C.terminals.memB z = false))
    (hSupport : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v ↔ omegaChartTerminalAt D v)
    (x y x' y' : Word (Child b))
    (hx : omegaChartVertex C x = omegaChartVertex D x')
    (hy : omegaChartVertex C y = omegaChartVertex D y') :
    FTree.schurSeq
      (fun u w =>
        FTree.dtnMat T₁ (FTree.addL C.terminals.memB l) u w +
        FTree.dtnMat T₂ (FTree.addL C.terminals.memB l) u w)
      l x y = omegaChartResponse D x' y' := by
  calc
    FTree.schurSeq
        (fun u w =>
          FTree.dtnMat T₁ (FTree.addL C.terminals.memB l) u w +
          FTree.dtnMat T₂ (FTree.addL C.terminals.memB l) u w)
        l x y =
      omegaChartResponse C x y :=
        omegaChartResponse_glue C G hterm hI hnd hl x y
    _ = omegaChartResponse D x' y' :=
      omegaChartResponse_common_omega_entry C D hSupport x y x' y' hx hy

end Rootless
end LocalStar
