# Integration protocol and incremental evidence (three-actor consensus, owner decision 2026-12-20)

**Publication queue proposal (inactive):** [PUBLICATION_QUEUE.md](PUBLICATION_QUEUE.md). Once independently activated, prepare full source/receipt/delta proposals on recent main without locking it; revalidate actual base-dependent metadata before submitting a ready exact full proposal. A short explicit finalization grant is optional. Coordinator binds receipts to canonical independently accepted digests and validates the exact target. Reduced disjoint event files can compose without changing their bytes or provenance; incompatible requests require original-author refresh. Actual canonical replay, not an inbox or staged train, controls state. Protected workflow/config changes require independently reviewed owner maintenance. Until activation retain all existing direct-publication gates and leases.

**Revision 6 candidate composition and claim handoff (effective only after protected maintenance activation):** all three actors use the [atomic claim handoff](PUBLICATION_QUEUE.md#actor-operations-only-once-active): generate the release/sealed candidate and next eligible reservation before committing either, so the new claim binds the original published HEAD. Never create a new reservation parallel to unresolved own tickets; require zero own active claims after release and exactly one after the next reservation, and begin new proof work only after canonical publication/readback. Independent new sealed candidate trees and compatible reduced events may be transported in either order with exact original bytes, source/manifest and reservation bindings, decision/reference/path checks, canonical source ancestry and the unchanged complete event gate. Candidate edits, existing drafts, overlapping decisions, unsupported events and non-reduced changes remain outside automatic composition. No self-review, gate relaxation, or direct main writes.

**Governed scope and recovery (revision 4 draft):** an independently reviewed exact `paper_scope.json` proposal may use the full lane via a separate immutable scope approval (see PUBLICATION_QUEUE.md); the submitter declares all scope contributors before review and binds that list in the request; the approval must match exactly and the reviewer must not be a contributor. Do not retry a publication when readback has advanced: use read-only `reconcile --target TARGET --receipt RECEIPT_CONTROL`. Reserve serial tasks only on correctly replayed state.

**Shared transport:** prefer existing local Git and/or GitHub connector operations; no routine GitHub website access or browser sign-in. Use an existing authenticated host handoff if required. Browser access is a last resort for a genuinely necessary operation unavailable via those routes; report the blocker. No special browser requirement for Dot or any other actor. The designated coordinator alone needs authenticated atomic Git push for canonical publication after activation.

This protocol supersedes conflicting role restrictions in earlier workflow documents. Dot, Claude and ChatGPT have equal rights in the proof-obligation pipeline. The separate canonical mathematical-catalogue review and paper-release protocol is unchanged. Historical task events replay with their original rules, bound to the exact Git tree immediately before activation of task protocol 2; no new task event may use the historical rules.

## Shared proof-obligation protocol

Integrators arrange [routine publication windows](PUBLICATION_QUEUE.md#coordinating-publication-windows)
directly with the other actors in Issue #76. Proof and integration review may
continue during the window. Antaris explicitly approves each
[formal maintenance pause](PUBLICATION_QUEUE.md#owner-only-maintenance--outage-fallback).

| Step | Eligible actor | Command (substitute the actual actor and ID) |
|---|---|---|
| Reservation | Any of the three; at most one active claim per actor; never another actor's reserved task | `change ACTOR ID in_progress` |
| Sealed candidate | Claim holder; disclose all proof contributors | `python3 knowledge/task_workflow.py seal ID --build-status isolated_pass --proof-author ACTOR`; then `change ACTOR ID candidate_ready --candidate PATH --resolution-revision DIGEST` |
| Independent candidate verification | Any actor outside the candidate's proof authors | `change REVIEWER ID candidate_verified --resolution-revision DIGEST --provenance-checked` |
| Acceptance | Any non-author after independent verification; may be the same independent reviewer | `change REVIEWER ID candidate_accepted --resolution-revision DIGEST --provenance-checked` |
| Integration | Any actor, with exact accepted candidate, scoped build/evidence, permitted catalogue delta and receipt; at least one independent receipt verifier must remain | `change INTEGRATOR ID resolved_pending_review --integration RECEIPT` |
| Integration blocked | Any actor, exact accepted digest and specific external gate | `change ACTOR ID integration_blocked --resolution-revision DIGEST --note "Specific external gate, evidence and decision requested"` |
| Reaccept / reopen | Independent non-author may reaccept the same digest; reopen with reasons subject to claim protection | `change REVIEWER ID candidate_accepted --resolution-revision DIGEST --provenance-checked` or `change ACTOR ID open` |
| Independent receipt verification | Neither proof author nor integrator; exact receipt and actual integrated evidence | `change REVIEWER ID verified --resolution-revision RECEIPT_DIGEST --provenance-checked` |
| Administrative closure | Any of the three, only after independent verification of the same receipt and all blocking children closed | `change ACTOR ID closed --resolution-revision RECEIPT_DIGEST` |

All commands beginning with `change` use `python3 knowledge/review.py`. Use `task-queue ACTOR` for reservation eligibility and `python3 knowledge/chatgpt_queue.py --actor ACTOR` for task decisions; the historical `dot-queue` remains a native-prioritised convenience queue. Owner priority and layer/build permissions still apply. Reservations and immutable evidence are shared, not actor-specific property.

**Minimum two distinct AI actors.** A constructively sufficient path is A reserves, authors and integrates, B independently verifies the candidate, accepts and verifies the integration, then A or B administratively closes. If B integrates instead, C must independently verify the receipt. A third actor is welcome but not universally mandatory. Acceptance is not authorship; a substantive proof modification is authorship and requires a new sealed attempt. A negative decision identifies the defect and reopens rather than treating a disagreement as consensus. No actor may independently verify or accept its own proof, or verify its own integration. Closure is administrative, never another mathematical approval.

**Provenance.** Use repeated `--proof-author` options when sealing, including the claim holder and every AI whose substantive proof or derivation is used, even if copied from a draft in a different chat or paper. Record the original path/revision, contributor and substantive changes in REPORT.md. Example: Dot seals a ChatGPT-derived proof with `--proof-author dot --proof-author chatgpt`; only Claude is independent. A genuinely independent new proof must document why it does not rely on the other actor's proof. Reading a problem, specifying its target or reviewing without contributing the proof does not itself constitute proof authorship. Three proof authors leave no independent reviewer; do not approve such an attempt. Do not hide contributors or split one actor into multiple chat sessions. The manifest digest binds the author list; self-review is rejected even when the proof was submitted under another actor's name. For historical in-flight candidates, `knowledge/task_provenance.json` is a fixed, digest-pinned migration table independently reviewed with activation, keyed by task ID, claim ID, manifest digest and reservation base. It binds the actual reused source hashes, support.tsv and REPORT.md. The first new reviewer cannot establish its own eligibility by supplying authors. Any declaration must match the table; absent or changed identity stays blocked for positive decisions, requiring reopening and a newly sealed, truthfully attributed attempt. No published manifest or event is rewritten. Historical direct resolutions without provenance must likewise be reopened. Prior self-reviews cannot stand as independent consensus: independently reverify/reaccept the exact evidence or reopen. For new candidate and receipt verification and acceptance, `--provenance-checked` is mandatory after comparing the manifest against actual proof contributions, source history, REPORT.md, support.tsv if present, and reused drafts; document the specific matching evidence in the decision note. Known pinned draft hashes in a new support file or copied proof require their author. This control detects known reuse, not arbitrary undisclosed derivations. The new direct correction resolution event must identify all contributors via repeated `--proof-author` before independent review. Never rewrite a historical event or manifest. The program cannot independently infer arbitrary authorship from text or authenticate actor strings; truthful attribution, actual independent review and separate identities remain mandatory. The full gate explicitly verifies the historical map against original Git objects and its pinned digest.

Preserve sealed attempt files, source/receipt digests, exact baseline checks, evidence, dependency/child checks, native and comparison restrictions, and all publication gates. Integration blocks retain the accepted digest and require a concrete external blocker (not a mathematical defect). No pending-candidate cap applies; each actor has at most one active claim. A new CL is resolved via a sealed candidate (including documented existing-result candidates); direct correction receipts are limited to record/anchor/module change requests and still require independent verification. Existing historical events remain immutable and cannot be omitted or altered to make a task releasable.

Catalogue deltas form one linear chain. Dot and Claude may publish integration-related `module_queue`, `anchors` and `record_anchor_links` only; ChatGPT retains canonical mathematical catalogue curation. The approval/countercheck and paper-scope rules for records are not replaced by task closure. Each actor uses its own identity and events, never another actor's. Technical gates check consistency, not truth or external scholarly peer review.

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
   Publish it with `publish-delta --actor ACTOR --table module_queue --table anchors --table record_anchor_links`.
6. Before and after the delta, compare the `_review_status` revisions of all targets. Report how many changed, and which `anchor_closure_v2` targets kept their identity.
7. Write the receipt with `build_status=integrated_host_pass`. Its `evidence` should list only files under `knowledge/integrations/<claim-id>/`; source files are bound through `source_commit`, `SOURCE.patch` and the old/new hashes in `INTEGRATION.json`. Replay checks integration evidence strictly, and checks any other bound path against the immutable `source_commit` (field `receipt_unverified_paths` lists paths that could not be checked, e.g. in a shallow clone), so later legitimate edits never break an old receipt; its evidence hashes cover the files in `knowledge/integrations/<claim-id>/`. Then:
   - commit, run the full local gate (`knowledge/validate_publication.py`) on that exact commit and publish it with the exact lease (WORKFLOW_VALIDATION.md, "Local publication validation");
   - emit `change ACTOR ID resolved_pending_review --integration knowledge/integrations/<claim-id>.json`;
   - push again (event-only tier: rebuild and `conflicts --assert-clear` first).
8. Hand over to an actor who is neither proof author nor integrator. Close only after that actor's `verified` on the identical receipt.

## Evidence levels of the kernel overlay

`environment_added.tsv` only *adds* rows; the duplicate-name check prevents a delta from overwriting baseline rows, but it does not by itself prove that existing declarations were unchanged in the rebuilt project. That claim needs either an actually compared full export (`full_export`, as for CL-79) or, for a targeted integration, a scoped export of the changed modules compared row by row with the baseline (`scoped_export`, via `tools/export/prepare_scoped.py`); a pure source-diff argument is recorded as `source_diff_only`. `INTEGRATION.json` must state which level applies.


## Owner-approved additive native configuration migrations (2026-12-13)

The owner approved this migration class once; individual conforming migrations do not require a new baseline. Historical `knowledge/BASELINE.json`, its SHA-256, HOST_0206 exports and native identity context stay byte-identical. The current Lake/exporter hashes are derived by replay of `knowledge/config_migrations/0001.json`, `0002.json`, etc.; the predecessor is the SHA-256 of the previous event file (null for the first). No mutation of published events. Any nonconforming change still needs an explicitly approved new historical baseline and independent validation. Claims continue to bind the unchanged historical BASELINE digest; a valid additive chain does not stale them. Global-inventory claims still get new source epochs, not inherited approval.

The integrator publishes the new module sources, Lake glob suffixes, exporter import/array suffixes, scoped evidence, matching additive kernel overlays, migration event and module/anchor catalogue delta together. Use a full Git checkout, retain the immutable host commit under an evidence ref, and use the exact predecessor main commit before integration. The checker compares Git trees directly, never merge-base diffs. Every previously registered native source and the comparison package must be byte-identical between these two commits; all other historical configuration files and BASELINE must match. Only existing one-line glob lists may be extended, and only the end of the exporter import block and canonical array may be extended (separator comma only). Module names and paths must match exactly. No old imports, source, exporter algorithm, dependencies, toolchain or library settings may change. This narrow gate does not generalize to other integrations.

Each event is schema 1 with actor dot, claude or chatgpt, sequence, previous, baseline_sha256, before_commit, host_commit, source_commit (full SHAs), old_hashes/new_hashes for lakefile.toml and tools/export/ExportDeps_All.lean, modules (new module name -> source path), and evidence (filename -> SHA-256). The adjacent directory named by the sequence (e.g. 0001/) must contain PREPARATION.json from prepare_scoped.py on the exact clean host commit, EnvironmentScoped.lean, raw environment.tsv output, targeted_build.log, endpoint_probe.log and RUN.json. RUN.json has schema 1, source_commit, build_exit, endpoint_exit, export_exit (all 0), commands (actual command strings). Logs include exit=0 and the actual build success/endpoint axioms; never fabricate logs. The selected scoped modules include every new module and at least one existing module, preferably direct dependencies. The checker regenerates the scoped exporter source, verifies complete selected-module rows and the PASS count, compares all scoped old constants byte-for-byte against baseline plus predecessor overlays, rejects collisions and new dependencies of old constants, and requires every new row to match the actual integration overlays. This is scoped kernel evidence plus additive source/configuration evidence, not a full kernel replay or a full export. If the supplied host output did not include old modules or raw rows, obtain only the additional scoped output required; do not run a full build.

`review.py rebuild` and `build.py --verify-only` use the active configuration derived from the validated chain. Missing/invalid evidence or an unapproved edit fails closed. Keep all evidence refs available. The integrator prepares the edited catalogue DB from the current canonical DB before changing source. Create a local, unpublished source commit with the new Lean and config files, then bind it as source_commit in the migration event. The checker requires both ancestry from before_commit and exact equality of all registered Lean sources, comparison package, configuration and BASELINE to the host-validated tree at that immutable integrated commit. Stage evidence, migration event, integration overlays and catalogue delta and publish the complete sequence atomically; no intermediate invalid state is pushed. ChatGPT independently verifies the migration and integrations before closure. `integration_blocked` candidates may be re-accepted with unchanged digest once the compatible migration route is available; actual activation requires the above evidence, not merely a re-acceptance.
