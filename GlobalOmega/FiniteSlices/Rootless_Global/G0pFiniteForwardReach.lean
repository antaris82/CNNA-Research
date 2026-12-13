import Rootless_Global.G0oFiniteSliceStrictGrowth

namespace LocalStar
namespace Rootless

variable {b : TreeN}

/-- The *forward* cone of one chosen spine origin, constructed entirely
inside the primitive homogeneous Ω-tree. Unlike `InFiniteSlice`, it does
not include the complete bi-infinite spine by definition. -/
inductive FiniteForwardReach (axis : Child b) : OmegaNode axis.idx → Prop where
  | origin : FiniteForwardReach axis (OmegaNode.spine TreeZ.zeroZ)
  | next (v : OmegaNode axis.idx) (h : FiniteForwardReach axis v)
      (c : Child b) :
      FiniteForwardReach axis (omegaStep axis.idx v c.idx)

/-- Every vertex in the selected forward cone belongs to the ambient
finite-arity slice. The converse is deliberately not assumed. -/
theorem finiteForwardReach_in_slice (axis : Child b)
    (v : OmegaNode axis.idx) (h : FiniteForwardReach axis v) :
    InFiniteSlice axis v := by
  induction h with
  | origin =>
      exact finiteSlice_spine axis TreeZ.zeroZ
  | next v hv c ih =>
      exact finiteSlice_step axis v c ih

/-- From a vertex already in the cone, a primitive ambient step remains
in the cone exactly when its direction belongs to the chosen finite arity. -/
theorem finiteForwardReach_step_iff (axis : Child b)
    (v : OmegaNode axis.idx) (hv : FiniteForwardReach axis v)
    (k : TreeN) :
    FiniteForwardReach axis (omegaStep axis.idx v k) ↔
      TreeN.PathLT k b := by
  constructor
  · intro hstep
    exact finiteSlice_edge_label_bounded axis v
      (omegaStep axis.idx v k) k
      (finiteForwardReach_in_slice axis _ hstep) rfl
  · intro hk
    exact FiniteForwardReach.next v hv ⟨k, hk⟩

/-- A forbidden direction leaves the chosen forward cone, but remains
an actual primitive Ω-edge. -/
theorem finiteForwardReach_outside_step (axis : Child b)
    (v : OmegaNode axis.idx) (hv : FiniteForwardReach axis v)
    (k : TreeN) (hk : ¬ TreeN.PathLT k b) :
    ¬ FiniteForwardReach axis (omegaStep axis.idx v k) := by
  intro hstep
  exact hk ((finiteForwardReach_step_iff axis v hv k).mp hstep)

end Rootless
end LocalStar
