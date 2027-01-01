# Shared outlet review

Base 270327d1d57675325473bdbf4d22dc532f8dc3e9. ReturnCheck.lean is Claude's unchanged dependency from 5c1828d9edfee262fb080eb0acd9f6a792e3b57a, evidence/claude/environment-return-review. Its SHA256 is 1c679fd250e31f096f067ed5dceab39e96dcf7a16c1c7e52d41fb41a55105daa.

Follow the environment-return README through Return.lean. Copy these files into the same build directory and run with Lean 4.35.0.

```bash
set -eu
lean -DwarningAsError=true -o ReturnCheck.olean ReturnCheck.lean
lean -DwarningAsError=true -o Shared.olean Shared.lean
lean AuditShared.lean
lean --run ReplayShared.lean
python3 shared_checks.py
```

Local checks used cached native dependencies and fresh evidence builds. Shared has 34 theorems. Of 59 named profiles, 50 use propext and Quot.sound, nine use Quot.sound alone. Replay returned 154/157 with three explicitly classified partial helpers. Removing the second store from the reflecting normal broke the proofs. The exact rational control passed 35721 updates.

* iso and reversible apply to the entire completion. law, arrive and outlet identify both local readings and exterior transport.
* diffFixed, nextSum and dark give the invariant, driven recurrence and a fixed family.
* bessel, loss, budget and bound control the full inlet and the register sum without a finite-support assumption.
* noFloor excludes a positive lower bound on squared sum. noLock treats an arbitrary positive lower bound on the sole occupied store. noSelection removes that assumption.
* hold and price give the exact coordinate condition and the cost of a constant preparation. The comparison with DarkFeedback.omega_attained and DarkThreshold.feasible_iff is conceptual. Neither theorem is needed in this proof.
