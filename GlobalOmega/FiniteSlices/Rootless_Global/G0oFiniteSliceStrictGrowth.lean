import Rootless_Global.G0nFiniteSliceRepresentatives

namespace LocalStar
namespace Rootless

variable {b : TreeN}

/-- Raising the finite arity preserves all vertices in the earlier slice. -/
theorem finiteSlice_succ_inclusion (axis : Child b)
    (v : OmegaNode axis.idx) (hv : InFiniteSlice axis v) :
    InFiniteSlice (Child.inclSucc axis) v :=
  finiteSlice_succ axis v hv

/-- The successor-arity slice has a primitive vertex that does not belong
 to the original slice. This is an exact strict-inclusion result, not
 a limiting construction and not a statement about effective responses. -/
theorem finiteSlice_succ_has_new_vertex (axis : Child b) :
    ∃ v : OmegaNode axis.idx,
      InFiniteSlice (Child.inclSucc axis) v ∧
        ¬ InFiniteSlice axis v := by
  let v : OmegaNode axis.idx :=
    omegaStep axis.idx (OmegaNode.spine TreeZ.zeroZ) b
  have hs : InFiniteSlice (Child.inclSucc axis)
      (OmegaNode.spine TreeZ.zeroZ) :=
    finiteSlice_spine (Child.inclSucc axis) TreeZ.zeroZ
  have hc : TreeN.PathLT b (TreeN.succ b) := TreeN.lt_succ_self b
  have hv : InFiniteSlice (Child.inclSucc axis) v :=
    finiteSlice_step (Child.inclSucc axis)
      (OmegaNode.spine TreeZ.zeroZ) ⟨b, hc⟩ hs
  exact ⟨v, hv, finiteSlice_not_all axis TreeZ.zeroZ⟩

end Rootless
end LocalStar
