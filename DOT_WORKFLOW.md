# Dot — autonomous proof-obligation worker

Roles follow [INTEGRATION_PROTOCOL.md](INTEGRATION_PROTOCOL.md): Claude verifies Dot candidates, ChatGPT counterchecks and accepts them, Claude integrates, ChatGPT verifies the integration, Claude closes.

This is the third role in CNNA: ChatGPT discovers, catalogues and counterchecks; Dot attacks recorded obligations and delivers isolated candidates; Claude independently reviews, host-validates and integrates. Antaris owns the final direction. The rules here supplement README.md and supersede the former collection-only restriction **for Dot's isolated candidate directory only**. All active mathematical sources, Lake configuration, host evidence and canonical catalogue rows remain unchanged by Dot. No new Lean audit modules.

## One invocation (two scheduled invocations per hour, serial)

1. Work in your local full CNNA-Research Git checkout and synchronize it to the exact current remote main read via the GitHub connector: reconstruct missing commits, trees and blobs byte-exactly and accept them only if every full object SHA matches the remote identity (never an approximate commit, never a hash mismatch). Start from a clean worktree at that exact main and run `python3 knowledge/review.py rebuild`. Read AGENTS.md, README.md, this file and the task's catalogue context. If the connector, the checkout or Python is unavailable, report the blocker; do not simulate writes.
2. Run `python3 knowledge/review.py dot-queue`. Resume the single active Dot claim first. Otherwise choose one suitable open/partial task, taking dependency order, existing reuse and available resources into account. The default queue prioritizes purely native obligations and linked follow-ups; other entries can be selected explicitly after checking their layer and feasibility. Owner assignments in `knowledge/dot_assignments.json` (owner decision 2026-12-13: comparison obligations CL-84, CL-85, CL-55, CL-58, CL-66) appear first, in their priority order, with an `owner_assignment` field. For these tasks the file authorises targeted builds in the Mathlib comparison project `CONTINUUM_RESEARCH/MATHLIB_BRIDGE` (pinned versions, no full comparison build) and states the comparison axiom rule (propext, Classical.choice, Quot.sound; no sorryAx or new axioms). Do not select closed, verified, candidate-ready, blocked, or needs-triage tasks. Do not duplicate existing work.
3. Before investigation, reserve the task and publish its event to main. Example (replace the ID):
   ```sh
   python3 knowledge/review.py change dot CL-21 in_progress --note "Reserved; checking the existing declarations and exact target"
   git add knowledge/events/dot/
   git commit -m "Dot: reserve CL-21"
   python3 -E -s -B knowledge/validate_event_publication.py check --base "$BASE" --target "$(git rev-parse HEAD)"
   ```
   `$BASE` is the synchronized remote main. Publish via the connector as described under "Connector publication" below; no full gate is needed (reduced tier, WORKFLOW_VALIDATION.md). If the check refuses, do not publish; report the reason. If `knowledge/PUBLICATION_HOLD.json` exists, stop and report the hold as blocker. Proceed only after the publication succeeded and was read back. If the update is rejected, stop, resynchronize and reconcile; never force or blindly merge competing claims. The append-only event chain is the lock, not a local note. Check the current claim_id, base_commit and claim_baseline in dot-queue. Only one Dot task is active at a time; ChatGPT and Claude must not independently attack or modify a reserved task.
4. Work in a separate candidate directory `candidates/<change-id>/<claim-id>/`. Search the entire relevant source/declaration graph and catalogue before writing code. Use exact FQNs, imports, signatures and hypotheses; distinguish mathematical proof, Lean implementation and interpretation. Perform the mathematical and Lean dry runs. Prefer the shortest reusable proof chain; no parallel arithmetic, mathlib in native sources, native_decide, sorry/admit, new axioms or unnecessary classical reasoning. Preserve existing project restrictions, allow only propext and Quot.sound for native endpoints. If the task requires a classical bridge, isolate it and explicitly mark the assumptions and layer.
5. Produce REPORT.md using candidates/README.md. Consult actual primary literature relevant to the mathematical claim, report exact citation/DOI/URL and what was checked, and distinguish existing results from additions. If inaccessible, mark unverified; never invent citations, test outputs or a literature gap. Search for counterexamples and missing conditions. Give a clear decision on whether the original task is solved, weakened, refuted, already present or unresolved.
6. Build in an isolated worktree against the reserved baseline and pinned Lean toolchain. Check actual dependencies and build their registered targets, then use `lake env lean <candidate-file>` with the correct import environment. Record commands, versions, exit statuses and output. Check each endpoint with #print axioms (temporary probe or candidate file; no new registered audit). For amendments to existing sources use a separate disposable worktree and record the precise reproducible patch/placement, keeping the proposed source in the candidate directory. Do not mutate active main sources, add candidates to lakefile.toml, commit .olean files or claim kernel validation from static inspection. When resources or tools are unavailable, record that fact and use partial/blocked, not PASS.
7. For each newly discovered proof obligation, search for existing equivalents first. While the parent is reserved, create a linked child:
   ```sh
   python3 knowledge/review.py followup dot CL-21 --note "Exact new obligation, premises, FQNs, and why existing results do not settle it" --blocking
   ```
   Omit --blocking for independent future work. A blocking follow-up prevents final closure of the parent. Do not split tasks merely to inflate completion counts.
8. End each invocation with persisted documentation and an honest state. For ongoing work, retain in_progress, update the note with the exact next step and save the draft in the same claim directory; resume it next time. Use partial when yielding a genuine incomplete result or blocked when a specific external prerequisite prevents progress. Preserve completed attempts; never modify a submitted manifest or its files.

## Submit an attempt

Use the claim-specific path shown in dot-queue. For every submitted attempt create REPORT.md; include source and raw build/axiom logs when available.

```sh
python3 knowledge/task_workflow.py seal CL-21 --build-status isolated_pass
# Use the candidate_dir and resolution_revision printed by seal:
python3 knowledge/review.py change dot CL-21 candidate_ready --candidate candidates/CL-21/<claim-id> --resolution-revision <digest> --note "Isolated candidate built; endpoints and exact scope in report"
git add knowledge/events/dot/ candidates/CL-21/<claim-id>/
git commit -m "Dot: submit CL-21 candidate"
python3 -E -s -B knowledge/validate_event_publication.py check --base "$BASE" --target "$(git rev-parse HEAD)"
```

Checkpoint commits of drafts in the open claim directory and the submission are reduced tier: run the same check on each exact commit before publishing it via the connector. After sealing, the directory is immutable.

### Connector publication

Dot publishes through the GitHub connector, never by force. Each publication is exactly one validated commit whose single parent is the synchronized remote main `$BASE` (`git rev-list --parents -n 1 "$TARGET"` gives `TARGET BASE`); several drafts are published one after another, each after its own check. Immediately before publishing, read the remote main again; if it is no longer `$BASE`, resynchronize, rebuild and regenerate instead of publishing. Create the blobs, tree and commit through the connector and verify that the created commit SHA equals the locally validated `$TARGET` (same tree, parent, author, committer, timestamps and message); if it differs, do not update the ref. Update `refs/heads/main` with `expected_sha=$BASE` and `force=false`, then read back main and its tree. Changes outside the reduced tier (WORKFLOW_VALIDATION.md, "Publication tiers") are not Dot's to publish. Integrations, catalogue deltas and any full-gate publication use Claude's authenticated host with the exact lease.

The supported manifest build statuses are isolated_pass, no_lean_change, not_run, failed and resource_stop. no_lean_change is only for a documented, already available result (not a way to turn an unproved theorem into a completion). candidate_ready requires isolated_pass or no_lean_change. For incomplete work seal with the truthful status and use the same change command with partial or blocked instead of candidate_ready. Partial/blocked releases the claim; a later attempt gets a new directory. A stale baseline must be reopened/revalidated against the current source, not relabelled. Persist the exact state and all event/manifest files together. Never commit generated RESEARCH.sqlite or CNNA_CHANGE_LIST.md.

## Independent review and closure

- Claude runs rebuild and changes --status candidate_ready. Review the exact manifest, mathematical statement, source binding, kernel/build evidence, axioms, literature and scope. On failure reopen with reasons: change claude ID open --note "...". On success: change claude ID candidate_verified --resolution-revision <candidate_digest> --note "...". Both use knowledge/review.py. Claude does not change candidate files or canonical theorem entries.
- ChatGPT runs changes --status candidate_verified, independently checks the exact candidate and review, and emits change chatgpt ID candidate_accepted --resolution-revision <candidate_digest> --note "...".
- Claude integrates the accepted candidate (INTEGRATION_PROTOCOL.md): source insertion, targeted host build, endpoint axioms, integration-related catalogue rows, evidence and the receipt at knowledge/integrations/<claim-id>.json (schema=1, change_id, candidate_sha256, source_commit, catalogue_records, documentation, build_status integrated_host_pass or existing_result_confirmed, evidence). Released mathematical statements are documented at release time. Claude submits change claude ID resolved_pending_review --integration <receipt-path>; ChatGPT verifies with change chatgpt ID verified --resolution-revision <receipt-digest>; Claude closes with change claude ID closed --resolution-revision <receipt-digest>. A blocking child must be closed before its parent. Integrations recorded before 2026-12-13 keep their historical roles. Retain all immutable events and evidence required by replay.
- Python checks workflow consistency and evidence hashes; it cannot judge mathematical correctness, validate log truth or authenticate an actor string. Those require independent source/kernel/host checks and separate GitHub identities/permissions. No scheduler is installed by these files. The Dot owner sets its recurring instructions and enables the necessary access.

## Output at the end of each run

Report task ID, status, claim/candidate path, exact Git commit, actual build result, new linked obligations, remaining blocker/next step. No quota target overrides correctness. A candidate is not a closed change.

## Validation and concurrency addendum

Follow [WORKFLOW_VALIDATION.md](WORKFLOW_VALIDATION.md) as the current shared policy. Never rebase an unpublished event commit after a rejected push; preserve drafts, discard only your own unpublished event, pull/rebuild, inspect the target and regenerate. Never remove published history. Do not release conflicted targets. Technical CI does not replace independent mathematical checks or external peer review. Owner decision (2026-12-13): the pending-candidate cap is removed. Submitted, verified, accepted and integration-blocked candidates do not prevent reserving the next eligible obligation. Continue serially after submission; only one active in_progress claim is allowed. All baseline, conflict, evidence and independent-review guards remain.

See INTEGRATION_PROTOCOL.md, owner-approved additive native configuration migrations. Keep BASELINE.json immutable; active configuration is replayed from the validated migration chain. No non-additive changes or unverified host evidence are permitted. Candidate bindings stay valid only within this class.
