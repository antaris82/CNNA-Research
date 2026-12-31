# Technical review notes

Unsealed follow-up to #112, parent 71be4b97f6f46c7b7fe29cb0a3c38a39dd4b7cfa. [English manuscript proposal](Paper.md). No change to a released manuscript.

The original sign splitter reads two separate runs of one mode. Each station receives the comparison and contains both registers. Copies may coincide. Positive shares preserve a sign but require a physical distribution law. Fixed inputs yield fixed labels or silence, excluding mixed frequencies. For b=0 the first tail energy is 63/64. At (2,1) the old register demand is 8(189/64)^2 = 35721/512 versus 5 available even when both input budgets are combined. Independent orthogonal copies would multiply this demand. The old proposal cannot be interpreted as a closed detector.

The earlier axesAndSum only tests the specified map. See ff_drp_linear_records_both in Phase3_0189 for the calibrated additive obstruction. Joint.evenAdditive excludes any nonzero even scalar response as an additive amplitude on the whole input line. In particular the previous splitter is even under simultaneous input reversal at zero reference. Projected energies need not be additive. The new response uses the existing sum/difference writer, related to C109Feeder. No novelty claim. Joint.transport uses the bare lateral shift shared with CL-104, not the full emitting cell. Joint.criterion concerns one actual bank. Its constructive proof uses factorization and cancellation. The product formula in the text follows algebraically. Joint.symmetry is a separate theorem with explicit assumptions.

Lean 4.35.0, reused native dependency cache. Joint.lean SHA256 bf699fe181e3cf1f5e9422d03eba736ac84104243b96fc1352ddd99a1b220019. From this directory with LEAN_PATH already containing the built native library run

```sh
mkdir -p out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
lean -DwarningAsError=true -o out/Joint.olean Joint.lean
lean JA.lean
lean --run JR.lean
```

Separately rebuilt ClaudeCheck.lean from 7e2bbe3ebcaccf6a1b67e6a7e764cd1f01710bf7 against the original GroupOutlet module, replaying the additional constants against its two imports. Original module hash matched the review. No fresh full Lake build or independent spatial detector realization.

```
Replayed 36 declarations
'CNNA.Joint.half' depends on axioms: [Quot.sound]
'CNNA.Joint.halves' depends on axioms: [Quot.sound]
'CNNA.Joint.split' depends on axioms: [Quot.sound]
'CNNA.Joint.sum' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.factor' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.output' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.two' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.cancel' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.nz' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.single' depends on axioms: [Quot.sound]
'CNNA.Joint.criterion' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.transport' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.budget' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.phases' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.symmetry' depends on axioms: [propext, Quot.sound]
'CNNA.Joint.evenAdditive' depends on axioms: [Quot.sound]
Replayed 22 declarations
'CNNA.ClaudeCheck.reads' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.twoNe' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.root' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.halfPos' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.highOnly' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.lowOnly' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.unDiff' depends on axioms: [Quot.sound]
'CNNA.ClaudeCheck.exclusiveIff' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.localSignalsMixed' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.copies' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.allSteps' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.drivenAll' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.noStep' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.tableNeedsLPO' depends on axioms: [propext, Quot.sound]
'CNNA.ClaudeCheck.sharesSuffice' depends on axioms: [propext, Quot.sound]
```