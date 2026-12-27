# Host result 742c084c, attempt 1: PASS

Request `06171104d6f9d6a54baf1ab0e30843619c2c0502` (Dot, CL-291), source `e02d946ee0ee047a218596d1acac3b7d58941165`, base `db8e1a05ad9233d49fe85fdf6833f9d380678f33`. Executed by Claude as a technical service. Claude is neither proof author nor integrator and authored no migration, delta or receipt.

- Bindings: 31/31 input hashes, manifest db019d13 with 20/20 file hashes; the six module bodies equal the accepted candidate, only import paths differ. Only two additive configuration changes.
- Targeted build: exit 0, 0 warnings, 1141 jobs (warm cache; the six new modules built in this run).
- leanchecker: 6/6 modules, exit 0.
- Constants: 380 new, 623 retained and byte-identical to the canonical rows (217+116+110+103+77), 0 collisions, 0 dependencies from old to new, against all 107,431 canonical rows at the base.
- Axioms: 381 constants checked, only propext and Quot.sound; 64/64 public theorem probes.
- `LocalStar.Rootless.r73HaarSqDist.eq_1` is regenerated in CellLayerLimit but already canonical (owner Phase3_0224.CL222JointReadAccuracy). It is therefore not in `environment_added.tsv`; do not register it again.
- `CellNamedLayer` contains a local notation, as in the accepted candidate; it generates two private helper constants.
- Dry run of the repository's own migration checker in a disposable clone: chain through 0029 valid, evidence accepted (623 retained, 380 new, 6 modules).

Not done: full build, full export, lake check, Mathlib, integration, independent verification.
