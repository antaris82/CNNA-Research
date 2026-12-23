# Review 16 · Author verification

[Scope](../../REVIEW16.md) · [Proof map](../../unit16/README.md) · [Compiler](toolchain.log) · [Build order](build.log) · [Axioms](axioms.log) · [Kernel replay](kernel.log) · [Finite controls](control.log)

* Lean 4.35.0 without Mathlib. The [replay](../../replay.py) checks source digests for 1,179 project inputs and 142 earlier studies. The calibration branch of 18 additional modules is outside the extension check. The new 58 modules were compiled from source in an isolated directory with warnings as errors. Earlier compiled dependencies were reused except for the rebuild below. All 440 previous study sources are unchanged.
* The audit of the extension in this import order covers 4,461 declarations, including 427 theorem constants, and reports the dependencies of 322 named theorems. Generated declarations may have different owners in a different order. The only allowed axioms are `propext` and `Quot.sound`. Kernel replay checks the module names in batches of four. After an environment restart at 56 modules the final pair was replayed in the retained build directory after comparing all 58 sources byte for byte. The kernel log combines the completed batches and this final pair. See the [full review instructions](../../REVIEW16.md).
* [Finite controls](../../unit16/check_backaction.py) independently calculate the age chain, marker permutations, occupied inverse, early and late contacts, interference, signed taps and cross accounts for several delays. They include 24,372 rational checks, then 246 separate 70-digit decimal checks of the tangent and radicals. These calculations do not supply Lean premises or serve as experimental data. The queue calculation operates on already emitted samples and does not simulate the source pilot.

## Rebuilt dependencies

The first audit against cached local imports rejected `Arrival.closed`. The path passed through `PaperELive.total`, `closed_balance`, `encoder_total` and `encoder_step`. In the mixed local state even a fresh upstream theorem and a consumer built earlier could give different transitive dependencies. The exact creation history of those cache files was not established.

The [same 50 H17 sources](../../live14/README.md) were rebuilt in the [original order](../review14/build.log) in a separate directory with priority on the import path. The [fresh dependency audit](rebuilt14.log) covers all 4,395 declarations and prints the four selected results along that path. The [dependency replay](rebuilt14-kernel.log) covers all 50 modules. The 58 new modules were then rebuilt against those imports. There was no change to the inherited Lean sources, theorem statements or axiom whitelist. Reusing an old consumer after replacing its dependency is not a clean check.

The [prior report](../review15/README.md) describes the product reservoir proof and its memory needs. No full fresh checkout build is claimed for this author run.
