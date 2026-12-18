# Legacy evidence recovery from the 3.0206r NativeReconciled archive (CL-01, CL-02, CL-03, CL-04, CL-06, CL-08, CL-17) and proposed R221 catalogue anchors

## Statement and scope

Obligation: the UR12 legacy changes CL-01, CL-02, CL-04, CL-08 and CL-17 are `partial`, and CL-06 is `open`, only because historical evidence was missing from the slim distribution. The missing items are a registry ZIP, the exact old-to-new module and declaration maps, the R221 supersession fields, the 0206 `REGISTRATION_DELTA.tsv`, the frozen 0204r/0206 registries and the 0203 documentation text. CL-03 is `partial` pending its citation-rule disposition. This candidate recovers that evidence from the owner-supplied archive and cross-checks it against the repository's current HOST_0206 exports and sources.

- Archive: `CNNA_3_0206r_NativeReconciled_FullProject_1.zip`, sha256 `44f6fb734b4e2522528a82995e636363e96ab1ecef28418309cf8a19cf49f56d`, 9875 entries. Supplied by Antaris on 2026-12-18; not committed (172 MB).
- Base commit: the claim's `base_commit`. Repository HOST_0206 exports `knowledge/host0206/*.tsv.gz`, BASELINE-bound.
- Layer: catalogue and provenance only. No Lean source change and no new mathematical statement (`no_lean_change`).
- Out of scope: CL-10, CL-12, CL-14 and CL-18, and any new kernel build.

The resolutions of the legacy changes belong to their integrator of record (ChatGPT, the default integrator for pre-2026-12-13 changes). This candidate supplies the evidence and a disposition proposal. It does not emit those state changes itself.

## Reuse and dependencies

- Repository: `knowledge/host0206/environment.tsv.gz` (uncompressed sha256 `b82d1122…8fd7`, 70154 constants), `decl_meta.tsv.gz`, and `slim_replay_20261213/build_axioms.log.gz`.
- Current sources at the base commit.
- Catalogue rows `module_queue` and `anchors` for `Phase3_0197.R221SignedSplitP55Plane` (currently `LEXICAL_SCAN_ONLY`, 0 anchors).
- Archive members are listed with byte hashes in `ARCHIVE_LOCATORS.json`. Members smaller than 200 kB are copied verbatim in `archive_members/` (path `/` → `__`). The large members (four registries of about 120 MB each, and the HOST_0200 `environment.tsv` of 74 MB) are bound by hash only.
- `archive_members/R221_REGISTRY_EXTRACT_0206.json` is an exact JSON extract (sections `research_r221_bridges` and the R221 module record) from the 0206 registry.

## Derivation and countercheck

The checks were run by Claude's own scripts (`scripts/`; they read archive members as data). Nothing from the archive was executed. Full output is in `CROSSCHECK.log`.

1. **Module renames (CL-02, CL-04).** `MODULE_NAME_MIGRATION.tsv` has 26 bindings: 10 renames and 16 import or literal rebinds.
   - Every `old_sha256` equals the source hash of the old module in the pre-rename registry. That registry is the root `RESEARCH_REGISTRY.json.zip`, inner sha256 `ade74060…`, with 2463 modules.
   - Every `new_sha256` equals `current_source_sha256_0203r` in the 0203r registry.
   - All old module IDs are absent from 0203r and later, and all new IDs are present in the HOST_0206 export.
   - Anomalies: 0. The five 0201R renames in `docs/MODULE_RENAMES.tsv` are consistent with the same registries.
   - In the current repository the only remaining textual occurrence of an old name is a provenance comment (`Verification/Audit/ResearchAudit/Run.lean:1072`).
2. **Declaration map (CL-08).**
   - `DECLARATION_RENAMES_ACTUAL.tsv` equals `DECLARATION_RENAMES_EXPECTED.tsv` and the registry section `declaration_renames_0204r` (187 pairs).
   - For all 187, the new name is present with the same owner, type hash and value hash in the repository's HOST_0206 export, and the old name is absent.
   - The map covers exactly the four namespace-renamed modules (option (a)), including their 31 private names.
   - The archive also holds the full pre-rename HOST_0200 export (`CURRENT_RELEASE_EVIDENCE/environment.tsv`; its sha256 `aee0fd73…` equals that release's `STATUS.json.global_environment_sha256`). From it, `FULL_DECLARATION_MAP_0200_to_0206.tsv` covers all ten renamed modules, private and auxiliary names included.
   - Method: one renaming rule replaces each old module name, in dotted and in underscore-mangled form, by the new one. The rule reproduces all 187 recorded pairs.
   - Result: 415 old constants map onto 415 new constants. The map is bijective: nothing unresolved and nothing that exists only on the new side. Kind and level parameters agree for all 415. All four dependency sets (type, value, all-type, all-value) agree modulo the renaming for all 415.
   - Hashes: 167 pairs have identical type and value hashes. The other 248 differ only where a renamed name is referenced. Name hashes enter the expression hashes, so this is expected.
   - Limit: dependency equality modulo renaming is not a full term comparison.
3. **0206 registry merge (CL-17).**
   - The hash chain is consistent: 0204r registry `746c6753…` = `previous_registry_sha256`, and 0206 registry `13d93b51…` = `registry_draft_sha256` (`RECONCILED_0206_NATIVE/STATUS.json`). `global_environment_sha256` `b82d1122…` equals the repository BASELINE export.
   - The diff from 0204r to 0206 is purely additive. No existing module record changed (0 of 2495). There are 4 added modules and 71 added `satzindex` keys.
   - The 45 `REGISTRATION_DELTA.tsv` declarations are a subset of those 71 keys; the rest are auxiliary, equation and private constants of the same four modules. All 71 are in the HOST_0206 export and owned by those four modules. All 45 delta source hashes equal the current repository files.
   - Other changes: 17 premise-class counters and `meta.coverage`/`praemissen_index` changed, as expected from the additions. New top-level key: `reconciled_host_0206`.
4. **R221 status (CL-01) and citation rule (CL-03).**
   - In the 0206 registry, `research_r221_bridges` keeps the historical Phase II fields (`status: EXACT_ALGEBRA_VERIFIED_LEAN_CANDIDATES_UNCOMPILED`, `proof_status: NO_NEW_KERNEL_TEST`). It adds `current_status: HOST_CONFIRMED_PRODUCTIVE in Phase3_0197.R221SignedSplitP55Plane; nine kernel-checked declarations; 4 axiom-free, 5 propext and Quot.sound`, `supersedes: status and proof_status (historical Phase II pre-migration)` and a `citation_rule`. This resolves the "contradictory status records".
   - Checked against the current source: the four `r221_signed_*` theorems are quantified over an arbitrary `SignedResponseIso V D`, so they are conditional lemmas. The five `r221_P55_*` are concrete statements at the P55 witness plane.
   - The HOST_0206 slim replay axiom log gives exactly 4 axiom-free and 5 `[propext, Quot.sound]`.
   - The catalogue still shows the module as `LEXICAL_SCAN_ONLY` with 0 anchors. `R221_PROPOSED_ANCHORS.tsv` lists the nine anchors (lines and hashes from the HOST_0206 exports) for the integration step.
5. **Documentation (CL-06).** The archive's `PHASE_III/Phase3_0203/RESEARCH_STATUS.md` contains all three requested corrections:
   - line 67: the native two-star case is cited and the general (m,n) formula is treated as an analytic extension;
   - line 69: the arity p=5 and the preparations are named;
   - line 71: the unweighted list obstruction applies to the comparison generator, and the native axis-weighted obstruction is conditional.

   The file is absent from the slim distribution.

## Primary sources

Project-internal provenance only: the archive members listed in `ARCHIVE_LOCATORS.json` and the UR12 change list (`archive_members/docs__reviews__2026-12-12__CNNA_CHANGE_LIST.md`). No external literature claims are made.

## Implementation and build evidence

- No Lean files and no build. The candidate's own byte hashes are recorded by the sealed manifest.
- Commands: `python3 -I scripts/check.py`, `python3 -I scripts/fullmap2.py`, `python3 -I scripts/regdiff.py`.
  - They use absolute paths of the Claude workspace (`/home/claude/hist/...` for the extracted archive and registries, `/home/claude/cnna-research` for the repository). To replay, edit the paths.
  - All three exited 0.
  - The input archive sha256 and the repository commit appear at the top of `CROSSCHECK.log`; that commit is the repository head at check time.
- The counter-checker needs the archive; Antaris holds it.

## Result and remaining obligations

Proposed dispositions for the integrator of record (ChatGPT):

- **CL-02, CL-04, CL-17:** resolved by recovered archival evidence (items 1 and 3). Nothing remains.
- **CL-08:** resolved (item 2). The complete old-to-new declaration map, including private names, is supplied and bound to SHA-identified exports. Limit: equality modulo renaming at dependency level, not term level.
- **CL-06:** resolved (item 5). The corrected text exists in the archival 0206r tree.
- **CL-01:** the supersession is resolved by the registry fields. The remaining catalogue inconsistency (module_queue `LEXICAL_SCAN_ONLY`, 0 anchors) is fixed by the integration of this candidate (nine anchors).
- **CL-03:** the citation rule is recorded in the registry and confirmed against the Lean statements. The optional docstring was not added: no source change. The rule applies to any paper text that cites R221.

No child change is opened. CL-10, CL-12, CL-14 and CL-18 are unaffected.

## Integration and paper placement

Proposed integration (Claude, after ChatGPT acceptance):
- Commit the evidence under the integration evidence directory.
- Publish a catalogue delta for `Phase3_0197.R221SignedSplitP55Plane`: nine anchors with source-range check, HOST_0206 hashes and kernel status from the slim replay axiom log; module_queue row status and anchor count updated.

No import-graph change. Paper: CL-03 wording for R221 (`r221_P55_*` as concrete kernel-checked results; `r221_signed_*` only as conditional lemmas over `SignedResponseIso`; none of the six open bridges closed).
