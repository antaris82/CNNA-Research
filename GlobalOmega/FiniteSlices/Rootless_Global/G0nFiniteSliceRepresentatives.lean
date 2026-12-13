import Rootless_Global.G0mFiniteSliceBoundary

namespace LocalStar
namespace Rootless

variable {b : TreeN}

/-- Every vertex of the image slice has exactly one finite-arity `Node`
representative. The witness is furnished by slice membership. -/
theorem finiteSlice_unique_node (axis : Child b)
    (v : OmegaNode axis.idx) (hv : InFiniteSlice axis v) :
    ∃ u : Node b axis, omegaNode axis u = v ∧
      ∀ w : Node b axis, omegaNode axis w = v → w = u := by
  obtain ⟨u, hu⟩ := hv
  refine ⟨u, hu, ?_⟩
  intro w hw
  exact omegaNode_injective axis (hw.trans hu.symm)

/-- A primitive ambient edge whose two endpoints are represented by
finite nodes has exactly one local child label witnessing it. -/
theorem finiteSlice_unique_edge_witness (axis : Child b)
    (u v : Node b axis)
    (h : ∃ k : TreeN,
      omegaStep axis.idx (omegaNode axis u) k = omegaNode axis v) :
    ∃ c : Child b, step axis u c = v ∧
      ∀ d : Child b, step axis u d = v → d = c := by
  obtain ⟨c, hc⟩ := (finiteSlice_reflect_ambient_edge axis u v).mpr h
  refine ⟨c, hc, ?_⟩
  intro d hd
  have hdc := congrArg (incoming axis) (hd.trans hc.symm)
  rw [incoming_step, incoming_step] at hdc
  exact hdc

end Rootless
end LocalStar
