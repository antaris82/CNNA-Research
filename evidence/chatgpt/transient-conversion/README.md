# Reproduction and scope

Parent commit 2d332c4f617d946ec812abe6714e1ecf90ff5f0a. Follow ../shared-outlet/README.md through Shared.olean with Lean 4.35.0. Copy the three new Lean sources and pulse_checks.py into that build directory with the same LEAN_PATH. Shared.lean was compared byte for byte with the parent version.

```bash
set -eu
lean -DwarningAsError=true -o Pulse.olean Pulse.lean
lean -DwarningAsError=true AuditPulse.lean
lean -DwarningAsError=true --run ReplayPulse.lean
python3 pulse_checks.py
```

Local run with cached dependencies and a fresh target build. The 27 theorems and ten definitions gave 37 named profiles, 34 with propext and Quot.sound and three with Quot.sound alone. Kernel replay relative to Shared returned 83/83 with no exclusions. Reversing the B shift alone broke route. The separate sparse rational simulation passed 35,152 updates for the integer cube from −6 to 6 over 16 steps. It checks the three rails only. No full repository build was run here.

* iso concerns all states. blank, first, loaded, convert, second and twoSteps identify the chosen preparation and its transfer.
* travel supplies the exact recurrence for every tail index. readings, reset and budget give the moving amplitudes, fixed-coordinate recovery and tail norm. The energy equality in the text follows by applying iso twice and expanding the orthogonal initial packet.
* same, opposite, lone, phase, background and cancellation establish amplitude identities. The numerical rows, nonzero conclusions, real equal-square case split and rearrangement of the cancellation equations are elementary consequences in the text. No event-count theorem is claimed.
