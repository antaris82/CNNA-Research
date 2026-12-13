import Rootless_F0_A0.PrimitiveOmegaCore

namespace LocalStar
namespace Rootless

variable {b : TreeN}

def InFiniteSlice (axis : Child b) (v : OmegaNode axis.idx) : Prop :=
  ∃ u : Node b axis, omegaNode axis u = v

theorem finiteSlice_spine (axis : Child b) (z : TreeZ) :
    InFiniteSlice axis (OmegaNode.spine z) :=
  ⟨Node.spine z, rfl⟩

theorem finiteSlice_parent (axis : Child b) (v : OmegaNode axis.idx)
    (hv : InFiniteSlice axis v) :
    InFiniteSlice axis (omegaParent axis.idx v) := by
  obtain ⟨u, hu⟩ := hv
  refine ⟨parent axis u, ?_⟩
  rw [omegaNode_parent, hu]

theorem finiteSlice_step (axis : Child b) (v : OmegaNode axis.idx)
    (c : Child b) (hv : InFiniteSlice axis v) :
    InFiniteSlice axis (omegaStep axis.idx v c.idx) := by
  obtain ⟨u, hu⟩ := hv
  refine ⟨step axis u c, ?_⟩
  rw [omegaNode_step, hu]

theorem finiteSlice_succ (axis : Child b) (v : OmegaNode axis.idx)
    (hv : InFiniteSlice axis v) :
    InFiniteSlice (Child.inclSucc axis) v := by
  obtain ⟨u, hu⟩ := hv
  exact ⟨inclNodeSucc axis u, (omegaNode_succ_coherent axis u).trans hu⟩

theorem finiteSlice_descend (axis : Child b) (v : OmegaNode axis.idx)
    (w : Word (Child b)) (hv : InFiniteSlice axis v) :
    InFiniteSlice axis
      (omegaDescend axis.idx v (ArityEmbedding.wordOmega w)) := by
  obtain ⟨u, hu⟩ := hv
  refine ⟨descend axis u w, ?_⟩
  rw [omegaNode_descend, hu]

theorem finiteSlice_incoming_bounded (axis : Child b)
    (v : OmegaNode axis.idx) (hv : InFiniteSlice axis v) :
    TreeN.PathLT (omegaIncoming axis.idx v) b := by
  obtain ⟨u, hu⟩ := hv
  rw [← hu, ← omegaNode_incoming]
  exact (incoming axis u).lt

theorem finiteSlice_edge_label_bounded (axis : Child b)
    (v w : OmegaNode axis.idx) (c : TreeN)
    (hw : InFiniteSlice axis w)
    (h : omegaStep axis.idx v c = w) :
    TreeN.PathLT c b := by
  have hc : omegaIncoming axis.idx w = c := by
    rw [← h]
    exact omegaIncoming_step axis.idx v c
  rw [← hc]
  exact finiteSlice_incoming_bounded axis w hw

theorem finiteSlice_unique_preimage (axis : Child b)
    (u v : Node b axis) (h : omegaNode axis u = omegaNode axis v) :
    u = v := omegaNode_injective axis h

theorem finiteSlice_reflect_step (axis : Child b) (u v : Node b axis)
    (c : Child b)
    (h : omegaNode axis u = omegaStep axis.idx (omegaNode axis v) c.idx) :
    u = step axis v c := by
  apply omegaNode_injective axis
  rw [omegaNode_step]
  exact h

theorem finiteSlice_vertex_cover (v : OmegaNode TreeN.zero) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      InFiniteSlice (zeroAxis hb) v := by
  obtain ⟨b, hb, u, hu⟩ := omega_vertex_union v
  exact ⟨b, hb, u, hu⟩

theorem finiteSlice_not_all (axis : Child b) (z : TreeZ) :
    ¬ InFiniteSlice axis (omegaStep axis.idx (OmegaNode.spine z) b) := by
  intro h
  obtain ⟨u, hu⟩ := h
  exact omega_new_direction_not_finite axis z u hu

end Rootless
end LocalStar
