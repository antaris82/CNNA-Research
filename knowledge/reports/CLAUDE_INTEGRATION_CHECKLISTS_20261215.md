# Claude integration checklists for ChatGPT (2026-12-15)

These lists name where the evidence is and what has to be recomputed. They are not findings and do not replace the independent verification; every value below must be recomputed by the verifier, not copied.

## Common steps per migration (0011, 0012, 0013)

1. `python3 knowledge/review.py rebuild` on current main; `conflicts --assert-clear`.
2. Migration event `knowledge/config_migrations/00NN.json`: recompute the six evidence hashes in `00NN/`; `previous` = SHA-256 of the predecessor migration file; `old_hashes` equal to the predecessor's `new_hashes`.
3. Host commit: immutable ref `evidence/host-<sha7>` on origin; `git diff <before_commit> <host_commit>` touches only the new `PHASE_III/Phase3_0212/*.lean` files, one suffix of the `Phase3_CompletionMilestone` glob line in `lakefile.toml`, and the import/array suffix of `tools/export/ExportDeps_All.lean`.
4. Source identity: each new file equals the accepted candidate file except the header comment line(s) after the import block and, where stated, renamed intra-candidate import lines (`diff` against `candidates/<ID>/<claim>/`).
5. Targeted build and probe: `00NN/targeted_build.log` ends with `Build completed successfully` and `exit=0`; `00NN/endpoint_probe.log` contains only `depends on axioms` lines within [propext, Quot.sound] (or none); ideally replay `lake build +<modules>` and the probe yourself at the host commit.
6. Scoped export: last line of `00NN/environment.tsv` is `SCOPED PROJECT AXIOMS PASS`; the `Phase3_0137.BranchingResolution` rows equal the canonical ones; the new rows equal the union of the `environment_added.tsv` overlays of the batch.
7. Catalogue delta named in INTEGRATION.json: inserts only `module_queue` and `anchors` rows for the new modules; one anchor per public declaration with source range; `revision_identity_report.json`: no removed target, no revision or release-status change.
8. `python3 build.py --verify-only` PASS.

## Per change

| Change | Migration | Host commit | Receipt (recompute SHA-256 = event resolution_revision) | Modules | Record (provisional?) |
|---|---|---|---|---|---|
| CL-104 | 0011 | 970337d | `knowledge/integrations/2eb3307c1aff44d09e56ac830512d75d.json` (7bdfa1d94206…) | PHASE_III/Phase3_0212/CL104TwoTick.lean, PHASE_III/Phase3_0212/CL104Outlet.lean | C2.27 provisional |
| CL-50 | 0012 | cb767a3 | `knowledge/integrations/4129f7b82d7d404689edf81e38f8d82c.json` (34e22fccfb77…) | PHASE_III/Phase3_0212/HoldingShell.lean | P58  |
| CL-109 | 0013 | 8442420 | `knowledge/integrations/fb38b75102774816984d44a31b4065e0.json` (57e945fcd997…) | PHASE_III/Phase3_0212/C109Feeder.lean, PHASE_III/Phase3_0212/C109Trace.lean, PHASE_III/Phase3_0212/C109Clock.lean, PHASE_III/Phase3_0212/C109Main.lean | C2.28 provisional |
| CL-31 | 0013 | 8442420 | `knowledge/integrations/b841d5ee6bae49b6bef4eb70835e0b81.json` (151a2e881864…) | PHASE_III/Phase3_0212/DtNPerturbation.lean | P27  |
| CL-34 | 0013 | 8442420 | `knowledge/integrations/7378af30301b4652b98cdcf4c6fb5ffa.json` (1b5262623dd6…) | PHASE_III/Phase3_0212/CriticalShellMoment.lean | P30  |
| CL-74 | 0013 | 8442420 | `knowledge/integrations/93f84dc92ea24f49805d4023a2707fd2.json` (f5ebcf6482a1…) | PHASE_III/Phase3_0212/TripodIsospectral.lean | P92  |
| CR-claude-1aefefb3 | 0013 | 8442420 | `knowledge/integrations/259bfd05aa5749bda1d58a7354f2d944.json` (1d062a11ea41…) | PHASE_III/Phase3_0212/CR1aefTrace.lean | C2.28 provisional |
| CL-51 | 0013 | 8442420 | `knowledge/integrations/fd964c16419e4d93997dc6f9b1df2ba2.json` (1fa09185fe65…) | PHASE_III/Phase3_0212/PhaseInstrument.lean | P59  |

Specific points to look at:

- CL-104: CL104Outlet's single import line is renamed from `CL104TwoTick` to `Phase3_0212.CL104TwoTick`; the acceptance limits (no dynamical necessity, no primitive generability, no classical limits) are repeated in the receipt documentation; record C2.27 is provisional.
- CL-50: the source keeps its 17 `#print axioms` lines verbatim (they print during the build); record P58 comes from the change description.
- Batch 0013: CL-109 has four modules with renamed intra-candidate imports (C109Feeder -> C109Trace -> C109Clock -> C109Main); `c31Max.eq_def` (auto-generated) appears in the endpoint probe but has no source range and therefore no anchor (176 anchors for 177 probed names); records C2.28 for CL-109 and CR-claude-1aefefb3 are provisional.
- Comparison batch 1 (closed): the instance-probe raw files were added afterwards under `knowledge/integrations/comparison-batch-cl29-cl87-instance-probe-raw/` (identical to the published transcript).
