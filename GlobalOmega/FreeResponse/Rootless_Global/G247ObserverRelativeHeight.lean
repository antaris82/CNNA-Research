import Rootless_Global.G160HeightDualProgress
import TreeAnalysis.OrderedField

open CSR CRing

namespace LocalStar
namespace Rootless

/-- Relative longitudinal coordinate: the observer fixes only an additive origin.
    This is a spatial height coordinate, not a derived physical time. -/
def omegaObserverRelativeHeight (axis : TreeN)
    (observer x : OmegaNode axis) : TreeZ :=
  omegaHeight axis x + -(omegaHeight axis observer)

theorem omegaObserverRelativeHeight_origin (axis : TreeN)
    (observer : OmegaNode axis) :
    omegaObserverRelativeHeight axis observer observer = TreeZ.zeroZ := by
  unfold omegaObserverRelativeHeight
  exact CRing.add_neg_cancel _

theorem omegaObserverRelativeHeight_step (axis : TreeN)
    (observer v : OmegaNode axis) (c : TreeN) :
    omegaObserverRelativeHeight axis observer (omegaStep axis v c) =
      omegaObserverRelativeHeight axis observer v + TreeZ.oneZ := by
  unfold omegaObserverRelativeHeight
  rw [omegaHeight_step]
  calc
    (omegaHeight axis v + TreeZ.oneZ) + -(omegaHeight axis observer) =
        omegaHeight axis v + (TreeZ.oneZ + -(omegaHeight axis observer)) :=
      CSR.add_assoc _ _ _
    _ = omegaHeight axis v + (-(omegaHeight axis observer) + TreeZ.oneZ) :=
      congrArg (fun t : TreeZ => omegaHeight axis v + t) (CSR.add_comm _ _)
    _ = (omegaHeight axis v + -(omegaHeight axis observer)) + TreeZ.oneZ :=
      (CSR.add_assoc _ _ _).symm

theorem omegaObserverRelativeHeight_descend (axis : TreeN)
    (observer v : OmegaNode axis) (w : Word TreeN) :
    omegaObserverRelativeHeight axis observer (omegaDescend axis v w) =
      omegaObserverRelativeHeight axis observer v + TreeZ.ofN (Word.depth w) := by
  unfold omegaObserverRelativeHeight
  rw [omegaHeight_descend]
  calc
    (omegaHeight axis v + TreeZ.ofN (Word.depth w)) + -(omegaHeight axis observer) =
        omegaHeight axis v + (TreeZ.ofN (Word.depth w) + -(omegaHeight axis observer)) :=
      CSR.add_assoc _ _ _
    _ = omegaHeight axis v + (-(omegaHeight axis observer) + TreeZ.ofN (Word.depth w)) :=
      congrArg (fun t : TreeZ => omegaHeight axis v + t) (CSR.add_comm _ _)
    _ = (omegaHeight axis v + -(omegaHeight axis observer)) +
          TreeZ.ofN (Word.depth w) :=
      (CSR.add_assoc _ _ _).symm

theorem omegaObserverRelativeHeight_change_origin (axis : TreeN)
    (oldObserver newObserver x : OmegaNode axis) :
    omegaObserverRelativeHeight axis newObserver x =
      omegaObserverRelativeHeight axis oldObserver x +
        omegaObserverRelativeHeight axis newObserver oldObserver := by
  unfold omegaObserverRelativeHeight
  exact (CRing.sub_add_sub
    (omegaHeight axis x) (omegaHeight axis oldObserver)
    (omegaHeight axis newObserver)).symm

theorem omegaObserverRelativeHeight_interval (axis : TreeN)
    (observer x y : OmegaNode axis) :
    omegaObserverRelativeHeight axis observer x +
      -(omegaObserverRelativeHeight axis observer y) =
        omegaHeight axis x + -(omegaHeight axis y) := by
  unfold omegaObserverRelativeHeight
  exact CRing.sub_sub_sub_cancel
    (omegaHeight axis x) (omegaHeight axis y) (omegaHeight axis observer)

end Rootless
end LocalStar
