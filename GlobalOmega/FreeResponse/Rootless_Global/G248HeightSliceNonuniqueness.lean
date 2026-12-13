import Rootless_Global.G247ObserverRelativeHeight

open CSR CRing

namespace LocalStar
namespace Rootless

/-- Two vertices have the same relative height exactly when they have
    the same primitive longitudinal height. -/
theorem omegaObserverRelativeHeight_same_slice_iff (axis : TreeN)
    (observer x y : OmegaNode axis) :
    omegaObserverRelativeHeight axis observer x =
      omegaObserverRelativeHeight axis observer y ↔
      omegaHeight axis x = omegaHeight axis y := by
  constructor
  · intro h
    unfold omegaObserverRelativeHeight at h
    exact CRing.add_right_cancel h
  · intro h
    unfold omegaObserverRelativeHeight
    rw [h]

/-- Changing only the observer origin preserves the full longitudinal foliation. -/
theorem omegaObserverRelativeHeight_slice_anchor_independent (axis : TreeN)
    (o p x y : OmegaNode axis) :
    (omegaObserverRelativeHeight axis o x =
        omegaObserverRelativeHeight axis o y) ↔
      (omegaObserverRelativeHeight axis p x =
        omegaObserverRelativeHeight axis p y) := by
  constructor
  · intro h
    exact (omegaObserverRelativeHeight_same_slice_iff axis p x y).2
      ((omegaObserverRelativeHeight_same_slice_iff axis o x y).1 h)
  · intro h
    exact (omegaObserverRelativeHeight_same_slice_iff axis o x y).2
      ((omegaObserverRelativeHeight_same_slice_iff axis p x y).1 h)

theorem omegaObserverRelativeHeight_siblings_equal (axis : TreeN)
    (observer v : OmegaNode axis) (c d : TreeN) :
    omegaObserverRelativeHeight axis observer (omegaStep axis v c) =
      omegaObserverRelativeHeight axis observer (omegaStep axis v d) := by
  unfold omegaObserverRelativeHeight
  rw [omegaSiblingSameHeight axis v c d]

/-- A clock value does not select one unique spatial node, even with a
    fixed orientation and fixed observer. -/
theorem omegaObserverRelativeHeight_not_injective (axis : TreeN)
    (observer v : OmegaNode axis) :
    ∃ x y : OmegaNode axis,
      x ≠ y ∧ omegaObserverRelativeHeight axis observer x =
        omegaObserverRelativeHeight axis observer y := by
  refine ⟨omegaStep axis v TreeN.zero,
    omegaStep axis v (TreeN.succ TreeN.zero), ?_, ?_⟩
  · apply omegaSiblingDistinctOfLabel axis v
    intro h
    exact TreeN.succ_ne_zero TreeN.zero h.symm
  · exact omegaObserverRelativeHeight_siblings_equal axis observer v
      TreeN.zero (TreeN.succ TreeN.zero)

end Rootless
end LocalStar
