import Rootless_Global.G0kFiniteOmegaSlices

namespace LocalStar
namespace Rootless

variable {b : TreeN}

/-- A single primitive global step stays in the selected finite-arity slice
exactly when its direction is among the selected `b` child labels. -/
theorem finiteSlice_step_iff_bounded (axis : Child b)
    (v : OmegaNode axis.idx) (hv : InFiniteSlice axis v) (k : TreeN) :
    InFiniteSlice axis (omegaStep axis.idx v k) ↔ TreeN.PathLT k b := by
  constructor
  · intro hw
    exact finiteSlice_edge_label_bounded axis v (omegaStep axis.idx v k) k hw rfl
  · intro hk
    exact finiteSlice_step axis v ⟨k, hk⟩ hv

/-- Edges of the ambient Ω-graph between vertices of a finite slice have
precisely the finite labels; no ambient edge is silently discarded. -/
theorem finiteSlice_induced_edges (axis : Child b)
    (v w : OmegaNode axis.idx) (hw : InFiniteSlice axis w) :
    (∃ k : TreeN, omegaStep axis.idx v k = w) ↔
      (∃ c : Child b, omegaStep axis.idx v c.idx = w) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    exact ⟨⟨k, finiteSlice_edge_label_bounded axis v w k hw hk⟩, hk⟩
  · intro h
    obtain ⟨c, hc⟩ := h
    exact ⟨c.idx, hc⟩

/-- The primitive step relation on the finite `Node` carrier agrees with
that induced from Ω, including reflection of every ambient edge. -/
theorem finiteSlice_reflect_ambient_edge (axis : Child b)
    (u v : Node b axis) :
    (∃ c : Child b, step axis u c = v) ↔
      (∃ k : TreeN, omegaStep axis.idx (omegaNode axis u) k = omegaNode axis v) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h
    exact ⟨c.idx, by rw [← hc, omegaNode_step]⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    have hb : TreeN.PathLT k b :=
      finiteSlice_edge_label_bounded axis (omegaNode axis u)
        (omegaNode axis v) k ⟨v, rfl⟩ hk
    let c : Child b := ⟨k, hb⟩
    have he : omegaNode axis v =
        omegaStep axis.idx (omegaNode axis u) c.idx := hk.symm
    exact ⟨c, (finiteSlice_reflect_step axis v u c he).symm⟩

end Rootless
end LocalStar
