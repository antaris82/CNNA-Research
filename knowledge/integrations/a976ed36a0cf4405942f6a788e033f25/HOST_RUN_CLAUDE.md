# Host result d40d2a5a, attempt 1: PASS

Request `107121b80350c6ba5b279c2bebd959e034087f5a` with addendum `e67107fa2b02871a92aa089e7b64d5e8df4bb8e9` (Dot; CL-283, CL-284, CL-285, CL-286, CL-289), source `fba34cbe279c9ff7735fe43e7d7e5df16c041a98`, base `abb52d3f38ddf35b0d87e5e6e6dc8908238ceddd`. Executed by Claude as a technical service. Claude is neither proof author nor integrator and authored no migration, delta or receipt.

- Bindings: 207/207 input hashes (203 plus 4 from the addendum), 5/5 acceptance events, 5/5 candidate manifests. The 10 target modules equal the accepted candidate files; the 35 support modules equal sources pinned in the candidates' `support.tsv`. Only import lines differ. `ExteriorChoice`, `SixArmBridge` and `TwoPulse` now import the registered `CL288JointStep`, whose body equals the pinned `JointStep`.
- Source change: 45 new modules and two additive configuration changes, nothing removed.
- Targeted build: exit 0, 0 warnings, 1178 jobs (warm cache; exactly the 45 new modules were built in this run).
- leanchecker: 45/45 modules, exit 0.
- Constants: 2333 new; 802 retained and identical to the canonical rows; 0 collisions and 0 dependencies from old to new, against all 107,811 canonical rows at the base.
- Axioms: 2341 constants checked, only propext and Quot.sound; 599/599 public theorem probes.
- The eight generated `eq_1` names of the addendum are regenerated in the new modules but already canonical. Name set, owners and rows match the addendum. They are not in `environment_added.tsv`; do not register them again.
- Dry run of the repository's own migration checker in a disposable clone: chain through 0030 valid, evidence accepted (802 retained, 2333 new, 45 modules).
- Separate optional R2 probe (`r2/`, not a criterion of this result): both archived statements type-check against the productive modules of 0029, exit 0, only propext and Quot.sound.

Not done: full build, full export, lake check, Mathlib, integration, independent verification.
