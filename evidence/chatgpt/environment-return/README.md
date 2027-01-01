# Environmental return review

Base 7acd88ecf336b98dac19b0da2c01c72759c46e56. Follow the twin-registers README through Twin.lean. Copy this directory into the temporary build directory and run with Lean 4.35.0.

```bash
set -eu
lean -DwarningAsError=true -o Return.olean Return.lean
lean AuditReturn.lean
lean --run ReplayReturn.lean
python3 return_checks.py
```

Return imports Twin directly. Claude's RecordCheck.lean at f302ff76a5abc72ca8b295b0f8b0f6ef7d06eafe under evidence/claude/twin-registers-review was separately rebuilt for the review. Cached dependencies required fresh builds of TreeAnalysis.Instances and Phase3_0269.RealProtectedDecision for that check. No edits to those sources were used.

The new module has 55 theorems. Local verification with cached native dependencies and fresh targets gave 67 named profiles, 58 with propext and Quot.sound, four with propext alone and five free. Replay returned 173/175 with only the two named partial runtime helpers for age and run omitted. Removing the exterior swap broke the proof. The reduced rational control checked 6318 time slices including nonzero exterior input, residual energy and the predicted tail totals.

* separate, outside, belowLab and home establish the actual cuts and mode locations.
* isometry, budget, sourceBudget and drainTest account for complete states.
* leaves, backIn, environmentalSignal and splitEnv test boundary coupling and the inactive remainder.
* readings, stored, permanent and both establish the finite-time obstruction. The arbitrary exterior quantifier requires a vanishing laboratory projection.
* threeA, threeB and threeExterior give the finite identities underlying the analytical tail calculation. The limiting fractions are not Lean limit theorems.
