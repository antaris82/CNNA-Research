# Two-contact register review

Base b7ef80049504bb77987595fa18fb4a034bf4e53f. GroupingCheck.lean is Claude's unchanged dependency from a96b9dc53b86b8634285a1d64ffa0813ee2dbfc4, evidence/claude/relative-contact-review, SHA256 a535ba353a741abafb1c0b0f6d1543d76ae895960b32e8a8bb93f83550d6354d.

Follow the relative-contact README through Phase.lean. Copy these files into the same working directory and run with Lean 4.35.0.

```bash
set -eu
lean -DwarningAsError=true -o GroupingCheck.olean GroupingCheck.lean
lean -DwarningAsError=true -o Twin.olean Twin.lean
lean AuditTwin.lean
lean --run ReplayTwin.lean
python3 twin_checks.py
```

Local verification used cached native dependencies and fresh evidence targets. Twin contains 27 theorems. Of 37 named profiles, 36 use propext and Quot.sound, one uses Quot.sound alone. Kernel replay returned 130/131 with only the individually checked partial runtime helper for run omitted. Removing the exchange broke its proof. The Python controls use exact fractions for both earlier histories, both three-pulse examples and 2187 signed histories with translations and empty tails.

* cuts, emit, exchange, release and law derive the update from projections and local maps.
* pure, archives, recordEnergy, history and occupied establish initial conditions, retention and conservation on represented states. No isometry claim is made for arbitrary vectors outside that family.
* translate tests one-slot covariance. permanent identifies two surviving nonzero coefficients. invariant proves the empty-tail identity. The numerical table is checked separately.
