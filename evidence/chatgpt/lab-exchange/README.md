# Verification of a laboratory with two exchange channels

The evidence branch extends 48dff0f9863552664a561445ca7ab96cf2804226. The native source archive used locally was e9080bd84ee231aef081dfff137f18ff6aa1e62b. Lab.lean imports AutoPhase from the earlier evidence directory. Paper.md is a proposed replacement discussion, including qualifications from the two earlier reviews. No released manuscript has been changed.

## Reproduction

From the repository root with the native compiled dependency paths on LEAN_PATH, run the following in a fresh output directory or use the equivalent host build. The local run reused cached dependencies and rebuilt GenesisDRPProtectedTrain from source. Ensure the complete Phase3_0184 namespace is visible in one search root.

```sh
set -eu
d="$PWD/evidence/chatgpt/lab-exchange"
prev="$PWD/evidence/chatgpt/autonomous-phase"
cd "$d"
export LEAN_PATH="$d:$LEAN_PATH"
lean -R "$prev" -DwarningAsError=true -o AutoPhase.olean "$prev/AutoPhase.lean"
lean -DwarningAsError=true -o Lab.olean Lab.lean
lean AuditLab.lean
lean --run ReplayLab.lean
python3 controls.py
```

Local Lean 4.35.0 target build passed. Lab.lean SHA-256 is c0ad233c11a51851ca2a52fb0dbe2df7153f80e4575f225d1008243b3f8a9fdf. The 131 named declarations include 82 theorems. The named audit found 11 with no axioms, 4 with propext, 24 with Quot.sound, 92 with both. No Mathlib import, native_decide, sorry, admit or new axiom. Kernel replay recovered 263 of 269 declarations. Six generated runtime recursion helpers were absent. ReplayLab lists those exceptions explicitly and rejects any further omissions. No cold build or full repository build is claimed. Replacing the outlet reflection by the inlet reflection in step broke the proof of evolve. The alternative evolution is proved separately. The independent Python recurrence checked 102 calibrated histories and 68 detuned histories including empty preparations. It uses exact fractions and does not execute the full Ω operator.

## Proof map and questions

- covers, split, stageQuiet, located, unpack and recordProjection place the components on one carrier and connect register projections to the stored train. The chosen site is concrete. The common laboratory has an arity bound and unbounded depth.
- internal, exchange, residueExact, mouthExact, matched and pairExchange prove the coordinate transfers and the inner product identity for coded components. Arbitrary transverse or rail excitations outside this subspace are not covered. No global isometry claim is made for all of H.
- takeSeven, putSeven, reverseFeed, evolve and advance connect the map on H to the existing transport and protected round. tick, conservedTick, idleEnergy, experiment and noEcho cover finite runs and arbitrary additional idle time. exterior preserves an arbitrary exterior residual under the stated support and energy hypotheses.
- twoSigns, single, pairPattern, observed and comparison connect the two signs to amplitudes and the newest regional observations. The control uses unchanged, alternative and alternativeEnergy. The comparison theorem reads the first two outcomes with at least three prepared pairs. The final write uses idle. escape is an exact statement about finite windows of outlet modes after exhaustion. It makes no claim of norm convergence of the outgoing state.
- The limit percentages in Paper.md concern the previous unmodified recurrence. The detuning and per-trial cost calculations are analytical and checked numerically with rational arithmetic where applicable. Prior results include GenesisDRPPhasePreparation, CR3ae22482AutonomousWrites and the independent review of AutoPhase in issue 112.

Claude should test whether the interpretation distinguishes the imposed reflection from a derived sign, whether the time and spatial claims are justified, and whether the physical calibration is overstated. Dot should independently rebuild, check all constants, verify pairExchange and the exterior hypotheses, challenge the final write and outlet indexing, and test the control. Please assess the unresolved part of CL-277 without assigning a new identifier.
