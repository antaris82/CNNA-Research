import Bridge.MarkedSpin.CL40Actual
import Kinematics.Task11SpinDet
-- CL-40 (claim 581a8cba23634f82935da90498281d3c): accepted candidate CL40Rotation.lean, body verbatim; integrated as comparison module Bridge.MarkedSpin.CL40Rotation.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

noncomputable section

namespace CL40
open Task9
open LocalStar LocalStar.Rootless Energy FTree Ground
open CSR CRing TField TOField TreeR
open CNNAComparison

theorem actual_rotation (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (q : ResponseSpinFixture.LiftedUnit) (s : Spin) :
    spinCoordinates (r175Coords o (p3fFrame4 o b c ρ)
      (p3ebVisibleAct o b (c::ρ) (ResponseSpinFixture.visible q)
        (r175Embed o (p3fFrame4 o b c ρ) (spinInput s)))) =
      Task11.spinLorEquiv (marked_spin_unit q) s := by
  apply Task11.spinToCl_injective
  rw [actual_visible, spinCoordinates_input, Task11.spinLorEquiv_apply, Task11.spinToCl_spinLor]

theorem marked_proper_lorentz (q : ResponseSpinFixture.LiftedUnit) :
    Task11.spinLorEquiv (marked_spin_unit q) ∈ Task10.GLor :=
  Task11.spinLorEquiv_mem_GLor (marked_spin_unit q)

theorem marked_fixed_axis (q : ResponseSpinFixture.LiftedUnit) :
    Task11.spinLorEquiv (marked_spin_unit q) sOne = sOne := by
  apply Task11.spinToCl_injective
  rw [Task11.spinLorEquiv_apply, Task11.spinToCl_spinLor, Task11.spinAct, Task11.spinToCl_one, _root_.mul_one]
  change liftQ (markQ q) * CliffordAlgebra.reverse (Q := q3) (liftQ (markQ q)) = 1
  have hc : Task11.cconj (markCl q) = CliffordAlgebra.reverse (Q := q3) (markCl q) := by
    change CliffordAlgebra.involute (CliffordAlgebra.reverse (Q := q3) (liftQ (markQ q))) = _
    rw [← liftQ_star, involute_liftQ]
    exact liftQ_star _
  exact hc ▸ (marked_spin_unit q).1

end CL40
