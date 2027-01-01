# Autonomous contact review

Base 7875eb711c611c1215f1c7670bb58c8c5bd5ae85. ClockCheck.lean is Claude's dependency from c535adca403d2269d0a5235ddc952ae2d0d5422c, evidence/claude/contact-wave-review, SHA256 89c13d30b08bb1c6d1c4e05554d89a0942b068d9cb94f7e4a5f8f82aa1f9658f.

Follow the contact-wave README through Wave.lean, then copy this directory into the same working directory and run with Lean 4.35.0.

```bash
set -eu
lean -DwarningAsError=true -o ClockCheck.olean ClockCheck.lean
lean -DwarningAsError=true -o Phase.olean Phase.lean
lean AuditPhase.lean
lean --run ReplayPhase.lean
python3 controls.py
```

Local checks used cached native dependencies. ClockCheck replayed 47/48 and Phase 103/106. Four individually listed partial compiler helpers are excluded. Phase has 25 theorems and 40 named profiles, 29 with propext and Quot.sound, 11 with Quot.sound alone. Replacing the round by identity broke the proof. Exact rational checks covered 3146 histories.

* pureTrain, empty, budget and equalStock identify the preparation and account for all energy.
* law and history derive the paired transformation with arbitrary empty intervals. translate proves full-state equality for a delay of one whole round.
* outcomes and reversal refer to the newest register amplitudes. The table evaluates the rational expressions in outcomes. The strict contrast reversal is proved in Lean. The one-slot whole-train delay example is an exact Python check.
* funded concerns an isolated bank component. It does not bound all future emissions from residual memory.
