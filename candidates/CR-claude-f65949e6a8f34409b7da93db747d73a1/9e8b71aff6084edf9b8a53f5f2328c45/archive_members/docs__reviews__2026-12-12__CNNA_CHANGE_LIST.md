# CNNA change list (opened 2026-12-12, host 3.0201 integration candidate; updated 2026-12-12, fifth round: host 3.0204)

Purpose: changes to metadata, naming and documentation found during the paper work. None of the items changes a mathematical statement. Historic evidence files are not to be edited; where they are stale, a superseding note goes into the current registry or documentation instead.

Each item has: finding, evidence (paths, hashes, own checks), proposed change, owner, status.

---

## CL-01 R221 module: contradictory status records

**Finding.** The file `PHASE_III/Phase3_0197/R221_Bruecken_Lean_Kandidaten.lean` is a productive, host-built module, but several records still describe it as an uncompiled candidate.

**Evidence.**
- Source: sha256 `2c3023e1f384d41ea0d92219cf2b9ded2f258d8f3d4946e67b4d6994e3fed951` (114 lines, 9 theorems).
  - It is listed in the PHASE_III `globs` of `lakefile.toml`.
  - `.olean` and `.ilean` exist under `.lake/build/lib/lean/Phase3_0197/`.
  - It is imported only by audit harnesses under `RECOVERY_EVIDENCE/HOST_0198*/` and `HOST_0199R/`. No productive module imports it (leaf).
- Own axiom probe on the host (`R221Probe2.log`):
  - 4 theorems are axiom-free: `r221_signed_negPair_involutive`, `r221_signed_split_minus_graph`, `r221_signed_split_conjugates_complex`, `r221_signed_complex_plus_to_minus`.
  - 5 theorems depend on [propext, Quot.sound]: `r221_P55_complex_square`, `r221_P55_split_square`, `r221_P55_coordinates_injective`, `r221_P55_J_not_sector_commutant`, `r221_P55_J_generator_energy`.
  - This matches `RECOVERY_EVIDENCE/HOST_0196/controls/INTEGRATION_COMPLETENESS_AUDIT.md` line 35.
- Records that agree with this (productive, kernel-checked):
  - `RESEARCH_REGISTRY.json` -> `modules[2444]`: `build_status` = `formal_status` = `HOST_CONFIRMED_PRODUCTIVE`; `satzindex_statuszahlen` = {kernelgeprueft: 9}.
  - `RESEARCH_REGISTRY.json` -> `satzindex["LocalStar.Rootless.r221_*"]`: `formal_status` = `kernelgeprueft`.
  - `INTEGRATION_COMPLETENESS_AUDIT.md` line 60: 0197 "host-integrated (HOST_0198 run)".
- Records that contradict it:
  - `RESEARCH_REGISTRY.json` -> `research_r221_bridges`:
    - `status` = `EXACT_ALGEBRA_VERIFIED_LEAN_CANDIDATES_UNCOMPILED`;
    - `proof_status` = `NO_NEW_KERNEL_TEST; mathematical models exact but not a Lean theorem about project carrier maps`.
  - `PHASE_II/RESEARCH_R221_BRIDGES/R221_HOST_STATUS.txt` (sha256 `5b1b54fc...c2e64`): `LEAN_STATUS=NOT_RUN`, `INTEGRATION=RESEARCH_ONLY_NOT_PRODUCTIVE`. This is a historic Phase II record.
  - `PHASE_II/RESEARCH_R221_BRIDGES/R221_Bruecken_Lean_Kandidaten.lean.pointer.json`: `status` = "isolated host guard PASS; registration prepared; historical source not active". This is a migration record and is consistent with the migration, but not with the registry section above.
- Registry file hash at the time of the check: `RESEARCH_REGISTRY.json` sha256 `ade74060bebd211cfc78b339c38bdc4e8583d76d5adbd8f0ca6307ced1d05bd8`.

**Proposed change.**
1. In `RESEARCH_REGISTRY.json` -> `research_r221_bridges`, keep the historic fields and add:
   - `current_status`: `HOST_CONFIRMED_PRODUCTIVE (Phase3_0197, HOST_0198 run); 9/9 kernel-checked; 4 axiom-free, 5 [propext, Quot.sound]`;
   - `supersedes`: `status, proof_status (Phase II, pre-migration)`;
   - `open_bridges`: unchanged. The six open bridges are NOT closed by the nine theorems (see CL-03).
2. Leave `R221_HOST_STATUS.txt` untouched (historic). Add a line to the current documentation index (or to `INTEGRATION_PENDING_0201.md` / the knowledge base) saying that the Phase II status file is superseded by `modules[2444]`.
3. The knowledge-base generator should take module status from `modules[*]` / `satzindex`, never from `research_*` sections.

**Owner.** ChatGPT (consolidation), host check by Claude. **Status.** implemented in the rename patch RENAME_0201R (see CL-02). The registry section `research_r221_bridges` gets `current_status`, `supersedes` and `citation_rule`. The historic Phase II files stay untouched. Awaiting consolidation.

---

## CL-02 Module names that say "candidate" for productive modules

**Finding.** Two productive Phase3_0197 modules carry "Kandidaten"/"Candidates" in their module names. The file name is the first thing an external reader or reviewer AI sees, and it suggests unverified content.
- `Phase3_0197.R221_Bruecken_Lean_Kandidaten`
- `Phase3_0197.G768NonvacuityCandidates` (sha256 `bd1677185cdd74b26241f0cde3cab0740c3a267c7e2c4b8a6791ecb964e3f5c4`). Its theorems (`r39AlternatingZero_app`, `r39TrackedHaarZero_nonempty`, `r39TrackedHaarZero_pinned`) are nonvacuity witnesses, also `HOST_CONFIRMED_PRODUCTIVE`.

**Proposed change.** Rename them, for example:
- `R221_Bruecken_Lean_Kandidaten` -> `R221_SignedP55Bridges`;
- `G768NonvacuityCandidates` -> `G768NonvacuityWitnesses`.

The rename has to cover the `lakefile.toml` globs, the registry entries (`modules`, `satzindex`, `research_r221_bridges.candidate_names` context) and the audit harness imports. Declaration names (`r221_*`, `r39*`) stay unchanged, so citations remain valid. Alternatively, keep the names and add a one-line module docstring "Productive module; name is historical". This is the minimal variant; there is no rebuild of dependents, because both modules are leaves.

**Owner.** ChatGPT (consolidation), Claude (host check). **Status.** decided by Antaris: rename, nothing ambiguous. The patch is built and host-checked on a full copy of the 3.0201 tree. It is not yet applied to the integration candidate; it is to be included in the consolidation.

**Final names (patch RENAME_0201R).**

| Old module | New module | Reason |
|---|---|---|
| Phase3_0174.GenesisHaarRelaxationTest | Phase3_0174.GenesisHaarNonRelaxation | content is the non-relaxation theorem; "Test" suggested a test harness |
| Phase3_0180.GenesisPrimitivePhaseProbeFixed | Phase3_0180.GenesisPrimitivePhasePartnerReadout | content is the phase readout against the fixed partner cut; "Fixed" suggested a bug-fix version of Phase3_0179.GenesisPrimitivePhaseProbe |
| Phase3_0197.G768NonvacuityCandidates | Phase3_0197.G768NonvacuityWitnesses | explicit nonvacuity witnesses |
| Phase3_0197.R221_Bruecken_Lean_Kandidaten | Phase3_0197.R221SignedSplitP55Plane | signed split/complex lemmas and P55 witness-plane statements |

`GenesisHaarRelaxationTest` was not a leaf: `Phase3_0180.GenesisRegionPreservingPhase` imports it. The patch therefore changes that import line, and only that line (old sha256 `a6b1a41f...809df`, new `c86094724b8214aa62a490072a98f11d3891fe870b3f600c575a68ca7733b109`). The four renamed sources are byte-identical. Declaration names are unchanged, except for the module prefix that Lean puts into private names; the registry `satzindex` keys and `typ_konstanten` entries are updated accordingly.

**What the patch changes (current files only).**
- file moves;
- `lakefile.toml` globs;
- `tools/export/PROJECT_MODULES.tsv` and `ExportDeps_All.lean`;
- `RESEARCH_REGISTRY.json`: `modules`, `satzindex`, `research_r221_bridges`, and a new section `module_renames`;
- `RESEARCH_REGISTRY.json.zip` and `CHECKPOINT/PACKED_FILES.tsv`;
- the regenerated knowledge projection (`knowledge.py build`);
- `CONTINUUM_RESEARCH/{STRUCTURE_INDEX.tsv, UNIFIED_THREAD.json, MAIN_THREAD.json, CNNA_CONTINUUM_FOIL_THREAD_MAP.md}`;
- the machine-bound `CANDIDATE_INDEX.tsv` of Phase3_0174/0180/0197;
- `CLEAN_MANIFEST.tsv`;
- the new file `docs/MODULE_RENAMES.tsv`.

Not changed: RECOVERY_EVIDENCE, CURRENT_RELEASE_EVIDENCE, CURRENT_KERNEL_OVERLAY, the historic CHECKPOINT records, the historic `phase_iii_*` registry sections and the Phase II pointer/status files. They keep the old names; `docs/MODULE_RENAMES.tsv` maps them.

**Host check of the patch (full copy of the tree).**
- Builds:
  - `lake build` of the four modules: PASS.
  - `Phase3_CompletionMilestone`: PASS (2 modules rebuilt).
  - Default targets: PASS.
  - Audit, ReleaseAudit, LocalStarAudit, ResearchAudit: PASS.
- Fail-closed axiom audit: 274 constants of the six affected modules, only propext / Quot.sound. The negative control is detected.
- The CLEAN_VERIFY inventory block and the seven sub-validators are identical to the unchanged baseline. Their only open item is the pre-existing Phase3_0201 registration gap, plus the frozen-0200 snapshot check, which fails in both.
- `materialize_large_files --check`: PASS.
- `git apply --check` of the patch against the unchanged tree: PASS. The binary registry zip is regenerated by the script, or taken from the delivered copy.
- `lake check` (full native kernel replay): NOT_RUN.

**How to apply.** Either use `git apply RENAME_0201R.patch` plus the delivered `RESEARCH_REGISTRY.json.zip`, or run:
1. `python3 rename_modules_0201r.py <root>`
2. `python3 -B PHASE_II/KNOWLEDGE_BASE_REV43/knowledge.py build`
3. `python3 rename_modules_0201r.py <root> --rebind`

---

## CL-03 Scope of the `r221_signed_*` lemmas (citation rule)

**Finding.** The four `r221_signed_*` theorems are abstract lemmas over the structure `SignedResponseIso V D` (GlobalOmega/FreeResponse/Rootless_Global/G107AbstractResponseDualAlgebra.lean:13, sha256 `3a467baf...05bd8`).
- The header comment of G107 says the structure "is NOT instantiated by an Omega DtN map in this module".
- The only instance in the tree is `omegaRepresentedResponseSignedIso` (G198RepresentedDualAlgebra.lean:118, sha256 `3f930b15...a688`; own probe: [Quot.sound]). It identifies a boundary vector with the Response functional it represents: `toDual x = <x>` with `OmegaRepresentedResponseDual` a one-field wrapper (G198:96). It is an isomorphism by construction, not the DtN map. The registry records "full continuous dual not identified".
- So `r221_signed_split_conjugates_complex` ("the split structure conjugates the complex structure to its negative") holds for that represented-dual instance. It is not a theorem about a DtN-based or continuous-dual identification.
- The five `r221_P55_*` theorems are concrete statements about the P55 witness plane (`omegaHaarSpectralComplex` at the binary/ternary witness, `r162SevenNormalizer`) and carry no such caveat.

**Proposed change.**
1. Paper and knowledge base:
   - cite `r221_P55_*` as kernel-checked concrete results;
   - cite `r221_signed_*` only as conditional lemmas over `SignedResponseIso`, naming the represented-dual instance;
   - do not present R221 as closing any of the six `open_bridges`.
2. Optional: add a sentence to the R221 module docstring stating this scope.

**Owner.** Antaris/ChatGPT (paper text), ChatGPT (docstring). **Status.** The citation rule is recorded in the registry by the rename patch (`research_r221_bridges.citation_rule`) and applied in my paper contribution (v0.5/v0.6, section 5, item 7). An optional docstring is still open.

---

## CL-04 Six further productive modules with status-like names (consolidation round)

**Finding.** These registered, productive modules contain theorems but carry names that suggest tests or prototypes:

| Module | Path | Theorems | Direct dependents |
|---|---|---|---|
| LocalStar.EnergyTests | LocalStars/Response/LocalStar/EnergyTests.lean | 22 | 4 |
| LocalStar.TreeTests | LocalStars/Response/LocalStar/TreeTests.lean | 40 | 3 |
| LocalStar.GroundedTests | Interdisciplinary/B10_B14/LocalStar/GroundedTests.lean | 20 | 2 |
| LocalStar.WiredTests | Interdisciplinary/B10_B14/LocalStar/WiredTests.lean | 32 | 2 |
| LocalStar.ResponseLorentzB13SelectionTest | LocalStars/Algebra/LocalStar/ResponseLorentzB13SelectionTest.lean | 2 | 3 |
| Rootless_F0_A0.RootlessPrototype | Interfaces/FiniteResponse/Rootless_F0_A0/RootlessPrototype.lean | 42 | 4 |

The modules under `Verification/Tests` (LocalStar.Tests, GreenTests, Task*Tests and others) are genuine test modules; their names are accurate and are not listed here.

**Why not in this round.** The first four are imported by the core aggregator `LocalStars/Core/LocalStar.lean`. A rename changes their `.olean` (module name and private names) and forces a rebuild of essentially the whole project, plus the textual registry anchors of the form `Module:line decl`.

**Proposed change.** Rename to content names derived from each module's main theorems. The names are to be proposed by ChatGPT with the consolidation; I check them against the sources. Use the same script pattern as RENAME_0201R (moves, import lines, lakefile, exporter, registry including anchors, bindings, manifest). Then run one full `lake build`, the four audits, `lake check` and CLEAN_VERIFY on the consolidated tree.

**Owner.** ChatGPT (names and patch), Claude (full host check). **Status.** open.

**(update, 3.0203)** ChatGPT proposes:

| Old module | Proposed name | My check against the declarations |
|---|---|---|
| EnergyTests | DeltaEnergyWitnesses | fits: delta energies plus small cases test2/test4 |
| TreeTests | FiniteTreeCertificatesAndExamples | fits: Boolean schedule checkers with soundness lemmas |
| GroundedTests | GroundedResponseIdentities | fits: root limits, free versus grounded |
| WiredTests | WiredResistanceIdentities | fits: terminal resistances |
| ResponseLorentzB13SelectionTest | ResponseLorentzB13UnitFormRejection | fits: unit form not admissible |
| RootlessPrototype | FiniteSubgraphSchurRealization | fits: address hull, finite-subgraph Schur reduction, closed-form two-star DtN |

I checked the names against the first declarations of each file, and for RootlessPrototype against all of its twoStar declarations. I did not read the full files. Still open: the full rebuild at consolidation.

---

## CL-05 Old module names in historic evidence (documentation only)

The old names remain in RECOVERY_EVIDENCE, CURRENT_RELEASE_EVIDENCE, CURRENT_KERNEL_OVERLAY, the historic CHECKPOINT records, the historic `phase_iii_*` registry sections (for example `phase_iii_integration_3_0175_compact.integrated_modules`), the Phase II pointer files and the per-round ANALYTIC_EVIDENCE.

This is intended, because historic evidence is not rewritten. `docs/MODULE_RENAMES.tsv` and the registry section `module_renames` give the mapping. The next host graph export will carry the new names.

**Status.** closed by documentation.

---

## CL-06 Documentation of 3.0202/3.0203 (from my host review)

1. PHASE_III/Phase3_0203/RESEARCH_STATUS.md and the 0203 summary present the two-star reduction as independent. The native case m = b-1, n = b is already kernel-checked:
   - `twoStarOuterB_cross_closed`, Interfaces/FiniteResponse/Rootless_F0_A0/RootlessPrototype.lean:617;
   - `twoStarOuterB_first_group_closed`, :625;
   - `twoStarOuterB_second_group_closed`, :632;
   - LocalStar.TwoStarSchur.

   Cite these and state the general (m,n) formula as an analytic extension.
2. The layered-detector table must name the arity (p = 5, the only rational case) and the preparations: weights proportional to 1..n, and (4,9,36) for n = 3. "Mittlere Restenergie" is the energy-weighted expectation over histories for one preparation.
3. The 0202 list obstruction (`ff_mc_sum_energy_excludes_single`) has no native instance. 0203 added the axis-weighted native form; the status text should say that the former applies to the comparison model only.

**Owner.** ChatGPT (text). **Status.** open.

---

## CL-07 Audit manifests after the ten-name migration (host 3.0203r)

**Finding.** The migration in 3.0203r left old module names in two module-name lists:
- Verification/Audit/LocalStarAudit/ExpectedModules.lean (5 names);
- Verification/Audit/ResearchAudit/FailClosed.lean (`Rootless_F0_A0.RootlessPrototype`).

`LocalStarAudit.Run` therefore failed closed in the first host run.

**Change.** Done in HOST_0203r_AUDIT_MANIFEST_FIX:
- the six literals renamed in place;
- `verify_source_migration.py` extended to module-name literals (26 changed bindings);
- all hashes rebound.

The second host run passes; see the 3.0203r host review.

**Owner.** ChatGPT (adopt the patch). **Status.** patch delivered.

---

## CL-08 Namespaces and documentation of the renamed modules (decision for Antaris)

**Finding.** Four renamed modules still declare the old status words as namespaces: `namespace LocalStar.TreeTests`, `LocalStar.EnergyTests`, `LocalStar.GroundedTests` and `LocalStar.WiredTests`. Their declarations are therefore named, for example, `LocalStar.TreeTests.validSchedule_of_check` and `LocalStar.WiredTests.five`. Other modules `open` these namespaces.

In addition, the docstrings in LocalStars/Core/LocalStar.lean (lines 281-326) and the lakefile.toml header comment still use the old module names.

**Options.**
- (a) Rename the namespaces together with the registry merge, with an old-to-new declaration map. This changes declaration names and registry keys.
- (b) Record that only module names were disambiguated, and keep the declaration names as historical identifiers.

The documentation fix is independent of this choice.

**Owner.** Antaris (decision), ChatGPT (patch), Claude (host check).

**Status.** Decided by Antaris (2026-12-12): rename cleanly, option (a). ChatGPT's provisional proposal to keep the namespaces is superseded.

Required in the release consolidation:
- new namespaces matching the new module names, for example `LocalStar.FiniteTreeCertificatesAndExamples`, or names chosen by content;
- updated `open` lines in all importers;
- an old-to-new declaration map, also covering private names, in MODULE_RENAMES and in the registry;
- regenerated graph and registry exports;
- the docstring and lakefile comment fixes.

Host check: full build, `lake check`, profiles and fresh exports, as in 3.0203r.

---

## CL-09 Lint fix for Phase3_0204 (host 3.0204)

`ff_sky_scalar_calibration` had an unused simp argument (`zero_add`). The isolated host check is fail-closed on warnings, so it stopped there.

HOST_0204_LINT_FIX removes the argument and rebinds the hash in CANDIDATE_INDEX.tsv (9 rows) and CLEAN_MANIFEST.tsv. No statement changes. The isolated rerun passes.

**Owner.** ChatGPT (adopt). **Status.** patch delivered.

---

Checks behind this list (first round; the second-round checks are listed under CL-02):
- own host probe of the nine `r221_*` theorems and of `omegaRepresentedResponseSignedIso` (`#print axioms`, Lean 4.35.0, host tree 3.0201 integration candidate);
- grep over the tree for importers;
- reading the registry sections named above.

No file of the host tree itself was changed. The rename patch was applied and checked on a full copy only.
