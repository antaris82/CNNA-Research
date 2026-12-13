import Rootless_Global.G0lFiniteSliceEdges

namespace LocalStar
namespace Rootless

variable {b : TreeN}

/-- For a vertex inside the selected slice, an out-of-arity primitive
step leaves that slice. It is still a genuine edge of the ambient Ω-tree. -/
theorem finiteSlice_outside_step (axis : Child b)
    (v : OmegaNode axis.idx) (hv : InFiniteSlice axis v)
    (k : TreeN) (hk : ¬ TreeN.PathLT k b) :
    ¬ InFiniteSlice axis (omegaStep axis.idx v k) := by
  intro hw
  exact hk ((finiteSlice_step_iff_bounded axis v hv k).mp hw)

/-- An exterior child of a finite slice still has its primitive parent in
that slice. This is a statement about unit edges, not a DtN boundary. -/
theorem finiteSlice_exterior_child_parent (axis : Child b)
    (v : OmegaNode axis.idx) (hv : InFiniteSlice axis v)
    (k : TreeN) (hk : ¬ TreeN.PathLT k b) :
    (¬ InFiniteSlice axis (omegaStep axis.idx v k)) ∧
      InFiniteSlice axis (omegaParent axis.idx (omegaStep axis.idx v k)) := by
  constructor
  · exact finiteSlice_outside_step axis v hv k hk
  · rw [omegaParent_step]
    exact hv

/-- A primitive ambient edge has a uniquely determined outgoing label,
regardless of the chosen finite-arity slice. -/
theorem omega_step_label_unique (axis : Child b)
    (v w : OmegaNode axis.idx) (k j : TreeN)
    (hk : omegaStep axis.idx v k = w)
    (hj : omegaStep axis.idx v j = w) : k = j := by
  have h := congrArg (omegaIncoming axis.idx) (hk.trans hj.symm)
  rw [omegaIncoming_step, omegaIncoming_step] at h
  exact h

end Rootless
end LocalStar
