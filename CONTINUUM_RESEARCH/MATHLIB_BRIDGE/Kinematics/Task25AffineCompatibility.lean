import Kinematics.Task25Final
import Kinematics.Task10Affine

/-!
# Task 25 — compatibility layer (NOT part of the intrinsic closure)

This module is deliberately **outside** the intrinsic import closure of Task 25: it imports
`Kinematics.Task10Affine`, which in turn imports the standard-comparison module
`Task10Compare`.  Nothing proved here is used by `Kinematics.Task25Final`.

Its only purpose is to certify that the comparison-free Task-25 repackaging of the B1–B3
affine data is *canonically the same* as the frozen `Task10` construction: the duplication in
`Task25AffineIntrinsicBase` is Lean-level engineering isolation and introduces no new
mathematics.

No statement here upgrades the standard identification `Task10.GP ≃ PoincarePlus`, and no
smooth structure is transported from any standard object.
-/

noncomputable section

open Task9

namespace Task25

/-- The Task-25 repackaging of the semidirect product is the frozen `Task10.GP` itself: the
two group structures are literally the same data. -/
def gpCompat : GP ≃* Task10.GP := MulEquiv.refl _

/-- The Task-25 affine action is the frozen `Task10.pact`. -/
theorem pact_compat (g : GP) (x : Spin) : pact g x = Task10.pact (gpCompat g) x := rfl

/-- Consequently the smooth Task-25 affine group acts exactly by the frozen `Task10` affine
action. -/
theorem gp25_pact_compat (p : GP25) (x : Spin) :
    GP25.pact p x = Task10.pact (gpCompat (gp25MulEquivGP p)) x := rfl

end Task25
