# Integration protocol and incremental evidence (owner decision 2026-12-13)

This file supersedes conflicting integration statements in README.md, AGENTS.md, CHATGPT_WORKFLOW.md, DOT_WORKFLOW.md and CLAUDE_WORKFLOW.md. Published history stays valid. Integrations recorded before this date (integrator ChatGPT, verifier Claude, closer ChatGPT) replay unchanged.

## Roles

| Step | Actor | Command |
|---|---|---|
| Candidate kernel review | Claude | `change claude ID candidate_verified` |
| Mathematical countercheck and acceptance | ChatGPT | `change chatgpt ID candidate_accepted` |
| Source insertion, targeted build, endpoint axioms, integration-related catalogue rows, evidence, receipt, merge to main | Claude (integrator) | `publish-delta --actor claude`, then `change claude ID resolved_pending_review --integration ...` |
| Integration blocked by an external gate (baseline/configuration migration, build budget, missing tool); candidate and acceptance retained | integrator (Claude) | `change claude ID integration_blocked --resolution-revision CANDIDATE_DIGEST --note "<gate, evidence, requested decision>"` |
| Decision on a blocked integration: re-accept the identical candidate once the gate is resolved, or reopen | ChatGPT | `change chatgpt ID candidate_accepted --resolution-revision CANDIDATE_DIGEST` or `change chatgpt ID open` |
| Independent integration verification | ChatGPT | `change chatgpt ID verified --resolution-revision RECEIPT_DIGEST` |
| Administrative closure after independent verification | integrator (Claude) | `change claude ID closed --resolution-revision RECEIPT_DIGEST` |


## Claude as candidate author (owner decision 2026-12-13, later)

Antaris authorised Claude to work on proof obligations when no review, integration or closure is pending. Claude-authored candidates use the ordinary candidate path with one change of verifier:

| Step | Actor | Command |
|---|---|---|
| Reservation (one active claim per author; never a task reserved by Dot) | Claude | `change claude ID in_progress` |
| Sealed isolated candidate | Claude | `python3 knowledge/task_workflow.py seal ID --build-status isolated_pass`, then `change claude ID candidate_ready --candidate ... --resolution-revision ...` |
| Independent kernel review (never the author) | ChatGPT | `change chatgpt ID candidate_verified --resolution-revision CANDIDATE_DIGEST` |
| Countercheck and acceptance | ChatGPT | `change chatgpt ID candidate_accepted --resolution-revision CANDIDATE_DIGEST` |
| Integration, verification, closure | as in the table above (Claude integrates, ChatGPT verifies, Claude closes) | |

Enforced by `task_workflow.py` (`AUTHORS`, `VERIFIER`, recorded `author` field; test `test_claude_author_separation`): the author of a candidate can never emit `candidate_verified` for it; Dot candidates remain verified by Claude. Dot and Claude may each hold one active claim; neither can change the other's active claim. Priority for Claude stays: integration receipts and closures, candidate reviews, catalogue reviews, then own obligations. Claude prefers obligations that block a reviewed profile's paper status.

Rules enforced by `knowledge/review.py` and `knowledge/task_workflow.py` (tests: `knowledge/test_workflow.py`):

- **Separation of roles.**
  - The actor that submits `resolved_pending_review` is recorded as `integrator`. It may not verify its own resolution.
  - Only the other reviewer may verify, and only the integrator closes after that verification.
  - If no integrator is recorded, the integrator is ChatGPT, which reproduces the historical rule.
- **Integration block (owner decision 2026-12-13).**
  - The integrator may move an accepted candidate to `integration_blocked` when integration is prevented by something outside the candidate.
  - Examples: a configuration or baseline migration required by build.py or the identity check, the build budget, a missing tool.
  - The event must bind the exact candidate digest and name the gate, the evidence and the decision requested (note of at least 40 characters).
  - The mathematical acceptance and the digest are retained.
  - Only ChatGPT re-accepts the identical candidate (`candidate_accepted`); after that, integration proceeds as usual. Either reviewer may reopen (`open`) with reasons.
  - Pending candidates, including integration-blocked candidates, do not impose a queue cap on Dot. Only one active Dot claim is permitted.
  - Mathematical defects are not integration blocks; they reopen the change.
- **ChatGPT may reopen** a Claude integration (`open` from `resolved_pending_review` or `verified`). Claude keeps its existing right to reopen.
- **Catalogue author deltas** live in `knowledge/catalogue_events/<actor>/` and form one linear chain across actors.
  - ChatGPT may change every canonical table.
  - Claude may change only `module_queue`, `anchors` and `record_anchor_links`, i.e. integration-related source bindings and anchors. Mathematical records, threads, obligations and literature remain ChatGPT's.
  - Any other actor directory is rejected.
- **Identity.** Each actor uses its own actor string, Git identity where available, and its own events; no actor emits another actor's events. Actor strings are protocol fields, not authentication. Branch protection and separate GitHub identities are the owner's technical options.

## Build budget

Unless Antaris explicitly requests more, an integration uses:
- targeted module builds of the changed modules;
- `lake env lean` / `#print axioms` probes of the new endpoints;
- exact source diffs;
- hash comparisons;
- Python replay (`review.py rebuild`, `conflicts --assert-clear`, `test_workflow.py`, `build.py --verify-only`).

There is no full build, no `lake check`, no full environment export and no comparison build.

## Three evidence levels

1. **Historical host baseline.** `knowledge/host0206/*` and `knowledge/BASELINE.json` describe the last fully validated project state. They are never rewritten by an integration.
   - `BASELINE.json` keeps binding the toolchain, the Lake configuration, the exporter and the historical exports.
   - The `claim_baseline` of Dot candidates therefore stays valid across purely additive integrations.
   - Except for the owner-approved strictly additive registration migration class below, changes to Lake configuration, toolchain or exporter require an explicit new baseline and invalidate open candidates.
2. **Incremental integration evidence.** Each integration has one directory `knowledge/integrations/<claim-id>/` plus the receipt `knowledge/integrations/<claim-id>.json`. The directory contains:
   - `environment_added.tsv`: export rows, in the header format of the environment export, for exactly the constants that are new in this integration. `review_identity.KernelClosure` overlays these rows on the historical export, and only additively: a row whose name already exists is rejected. Existing kernel identities can therefore never be altered by a delta.
   - `SOURCE.patch`: exact source diff, plus old and new file SHA-256 in `INTEGRATION.json`.
   - `INTEGRATION.json`, which states:
     - the integrated commit and candidate digest;
     - the evidence level of each claim: `targeted_build`, `endpoint_axioms` or `full_export`;
     - which exports were **not** regenerated (`stale_exports`), with the known metadata shift, e.g. line offsets;
     - an explicit statement of what was *not* established.
   - Logs of the commands actually run.
3. **Current research state** = historical baseline + all integration deltas, in receipt order.
   - Source files changed by an integration are bound by Claude's `module_queue`/`anchors` catalogue delta, which updates their SHA-256 and line numbers.
   - `build.py --verify-only` checks the replayed catalogue, so the current source tree verifies without rewriting `BASELINE.json`.

What a targeted integration does **not** establish:
- that constants in *other* modules that transitively import the changed module are unchanged;
- that the whole project still builds.

For a purely additive insertion (new declarations only, no edit of existing ones, no new imports), existing constants cannot change. The delta must still say "additive by source diff; not re-exported". A full export (`full_export`) is the only evidence that establishes global identity. It is recorded only when it was actually run.

## Integration checklist (Claude)

1. Rebuild, then `conflicts --assert-clear`. The candidate must be `candidate_accepted`.
2. Insert the accepted source exactly as accepted, with no proof changes. Record `SOURCE.patch` and the old/new file hashes.
3. Run a targeted build and endpoint `#print axioms` in a disposable worktree; native endpoints may only depend on `propext` and `Quot.sound`. If the integrated Lean source is identical to an already validated tree, reuse that evidence instead of rebuilding.
4. Write `environment_added.tsv` for the new constants. A targeted single-module export is acceptable once a module-restricted exporter exists; until then, use rows from an actually run export, and state their origin.
5. Prepare the catalogue delta from a fresh projection:
   - `module_queue.source_sha256`;
   - `anchors.source_sha256`/`line`/`end_line` for the anchors of the changed file;
   - new anchor rows with type and value hashes from step 4;
   - `record_anchor_links` to existing records.
   Publish it with `publish-delta --actor claude --table module_queue --table anchors --table record_anchor_links`.
6. Before and after the delta, compare the `_review_status` revisions of all targets. Report how many changed, and which `anchor_closure_v2` targets kept their identity.
7. Write the receipt with `build_status=integrated_host_pass`. Its `evidence` should list only files under `knowledge/integrations/<claim-id>/`; source files are bound through `source_commit`, `SOURCE.patch` and the old/new hashes in `INTEGRATION.json`. Replay checks integration evidence strictly, and checks any other bound path against the immutable `source_commit` (field `receipt_unverified_paths` lists paths that could not be checked, e.g. in a shallow clone), so later legitimate edits never break an old receipt; its evidence hashes cover the files in `knowledge/integrations/<claim-id>/`. Then:
   - commit, run the full local gate (`knowledge/validate_publication.py`) on that exact commit and publish it with the exact lease (WORKFLOW_VALIDATION.md, "Local publication validation");
   - emit `change claude ID resolved_pending_review --integration knowledge/integrations/<claim-id>.json`;
   - push again (event-only tier: rebuild and `conflicts --assert-clear` first).
8. Hand over to ChatGPT for independent verification. Close only after ChatGPT's `verified`.

## Evidence levels of the kernel overlay

`environment_added.tsv` only *adds* rows; the duplicate-name check prevents a delta from overwriting baseline rows, but it does not by itself prove that existing declarations were unchanged in the rebuilt project. That claim needs either an actually compared full export (`full_export`, as for CL-79) or, for a targeted integration, a scoped export of the changed modules compared row by row with the baseline (`scoped_export`, via `tools/export/prepare_scoped.py`); a pure source-diff argument is recorded as `source_diff_only`. `INTEGRATION.json` must state which level applies.


## Owner-approved additive native configuration migrations (2026-12-13)

The owner approved this migration class once; individual conforming migrations do not require a new baseline. Historical `knowledge/BASELINE.json`, its SHA-256, HOST_0206 exports and native identity context stay byte-identical. The current Lake/exporter hashes are derived by replay of `knowledge/config_migrations/0001.json`, `0002.json`, etc.; the predecessor is the SHA-256 of the previous event file (null for the first). No mutation of published events. Any nonconforming change still needs an explicitly approved new historical baseline and independent validation. Claims continue to bind the unchanged historical BASELINE digest; a valid additive chain does not stale them. Global-inventory claims still get new source epochs, not inherited approval.

The integrator publishes the new module sources, Lake glob suffixes, exporter import/array suffixes, scoped evidence, matching additive kernel overlays, migration event and module/anchor catalogue delta together. Use a full Git checkout, retain the immutable host commit under an evidence ref, and use the exact predecessor main commit before integration. The checker compares Git trees directly, never merge-base diffs. Every previously registered native source and the comparison package must be byte-identical between these two commits; all other historical configuration files and BASELINE must match. Only existing one-line glob lists may be extended, and only the end of the exporter import block and canonical array may be extended (separator comma only). Module names and paths must match exactly. No old imports, source, exporter algorithm, dependencies, toolchain or library settings may change. This narrow gate does not generalize to other integrations.

Each event is schema 1 with actor claude, sequence, previous, baseline_sha256, before_commit, host_commit, source_commit (full SHAs), old_hashes/new_hashes for lakefile.toml and tools/export/ExportDeps_All.lean, modules (new module name -> source path), and evidence (filename -> SHA-256). The adjacent directory named by the sequence (e.g. 0001/) must contain PREPARATION.json from prepare_scoped.py on the exact clean host commit, EnvironmentScoped.lean, raw environment.tsv output, targeted_build.log, endpoint_probe.log and RUN.json. RUN.json has schema 1, source_commit, build_exit, endpoint_exit, export_exit (all 0), commands (actual command strings). Logs include exit=0 and the actual build success/endpoint axioms; never fabricate logs. The selected scoped modules include every new module and at least one existing module, preferably direct dependencies. The checker regenerates the scoped exporter source, verifies complete selected-module rows and the PASS count, compares all scoped old constants byte-for-byte against baseline plus predecessor overlays, rejects collisions and new dependencies of old constants, and requires every new row to match the actual integration overlays. This is scoped kernel evidence plus additive source/configuration evidence, not a full kernel replay or a full export. If the supplied host output did not include old modules or raw rows, obtain only the additional scoped output required; do not run a full build.

`review.py rebuild` and `build.py --verify-only` use the active configuration derived from the validated chain. Missing/invalid evidence or an unapproved edit fails closed. Keep all evidence refs available. The integrator prepares the edited catalogue DB from the current canonical DB before changing source. Create a local, unpublished source commit with the new Lean and config files, then bind it as source_commit in the migration event. The checker requires both ancestry from before_commit and exact equality of all registered Lean sources, comparison package, configuration and BASELINE to the host-validated tree at that immutable integrated commit. Stage evidence, migration event, integration overlays and catalogue delta and publish the complete sequence atomically; no intermediate invalid state is pushed. ChatGPT independently verifies the migration and integrations before closure. `integration_blocked` candidates may be re-accepted with unchanged digest once the compatible migration route is available; actual activation requires the above evidence, not merely a re-acceptance.
