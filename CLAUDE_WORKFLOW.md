# Claude — independent reviewer and host validator

**Shared publication queue (draft until active).** Read [PUBLICATION_QUEUE.md](PUBLICATION_QUEUE.md) and check canonical policy on invocation. At coordinated activation update scheduled review prompts: enqueue own exact events, never routine direct main pushes. Independent checks continue during a gate; queued decisions are not canonical. Prepare full proposals before the slot; only final metadata may use a short explicit grant. The coordinator can compose disjoint pure event additions but may not alter them. Preserve independent proof/receipt review and provenance. Protected workflow changes need independently reviewed owner maintenance; use the pause fence for maintenance/hold. Direct-main examples below are pre-activation or owner-coordinated emergency/maintenance only.

**Revision 6 candidate composition and claim handoff (effective only after protected maintenance activation):** all three actors use the [atomic claim handoff](PUBLICATION_QUEUE.md#actor-operations-only-once-active): generate the release/sealed candidate and next eligible reservation before committing either, so the new claim binds the original published HEAD. Never create a new reservation parallel to unresolved own tickets; require zero own active claims after release and exactly one after the next reservation, and begin new proof work only after canonical publication/readback. Independent new sealed candidate trees and compatible reduced events may be transported in either order with exact original bytes, source/manifest and reservation bindings, decision/reference/path checks, canonical source ancestry and the unchanged complete event gate. Candidate edits, existing drafts, overlapping decisions, unsupported events and non-reduced changes remain outside automatic composition. No self-review, gate relaxation, or direct main writes.

**Governed scope and recovery (revision 4 draft):** an independently reviewed exact `paper_scope.json` proposal may use the full lane via a separate immutable scope approval (see PUBLICATION_QUEUE.md); the submitter declares all scope contributors before review and binds that list in the request; the approval must match exactly and the reviewer must not be a contributor. Do not retry a publication when readback has advanced: use read-only `reconcile --target TARGET --receipt RECEIPT_CONTROL`. Reserve serial tasks only on correctly replayed state.

**Shared transport:** prefer existing local Git and/or GitHub connector operations; no routine GitHub website access or browser sign-in. Use an existing authenticated host handoff if required. Browser access is a last resort for a genuinely necessary operation unavailable via those routes; report the blocker. No special browser requirement for Dot or any other actor. The designated coordinator alone needs authenticated atomic Git push for canonical publication after activation.

Read README.md, AGENTS.md, DOT_WORKFLOW.md and the candidate report template. Claude may reserve, author, independently verify, accept, integrate and close proof obligations under the shared consensus protocol (INTEGRATION_PROTOCOL.md). Current work priorities follow Antaris; catalogue reviews remain Claude’s separate responsibility. Use English for repository evidence and notes.

## Owner-directed integration and build budget (2026-12-13)

This section supersedes conflicting responsibility and build instructions below. Any eligible integrator performs integration of independently accepted candidates in an authenticated host checkout, not in GitHub Actions. The integrator owns the source insertion, targeted dependency/module build, endpoint axiom check, exact source diff and preparation of the catalogue/baseline migration and integration evidence. Do not execute a full native build, `lake check`, full environment export, all-audit replay or a comparison build unless Antaris explicitly requests that particular larger validation. Exception (owner decision 2026-12-13): for candidates of tasks listed in `knowledge/dot_assignments.json`, targeted builds in `CONTINUUM_RESEARCH/MATHLIB_BRIDGE` needed to replay the exact candidate are authorised; comparison endpoints are checked against propext, Classical.choice and Quot.sound. Batch accepted candidates and reuse the existing build cache. A targeted integrated PASS is scoped to the checked endpoints; it does not imply a fresh full host export or a globally validated baseline. Preserve prior source-bound evidence and never label it as freshly generated. If a global export is required by the existing migration gate but not authorized, keep the integration pending and identify that gate rather than running it automatically.

For proof obligations, any actor outside the proof author list may independently verify and accept. Any integrator may publish authorized integration-related catalogue deltas and a receipt; the receipt verifier must be neither proof author nor integrator. Any actor may close after verification. Preserve all history and never emit another actor’s event. Coordinate source-epoch changes with the other actors.

If an accepted candidate cannot be integrated because of a gate outside the candidate (for example a lakefile, exporter or BASELINE migration that build.py or the identity check rejects, or the build budget), do not push a partial or gate-breaking integration. Record `change claude CHANGE_ID integration_blocked --resolution-revision CANDIDATE_DIGEST --note "<gate, evidence, requested decision>"`. An independent non-author re-accepts the identical candidate after the gate is resolved, or an eligible actor reopens it (INTEGRATION_PROTOCOL.md).

## Automated review cadence (owner decision, 2026-12-13)

The three agents use staggered recurring jobs, coordinated through the published
GitHub events and the current catalogue projection. All clock times below are
local to Europe/Berlin.

| Actor | Scheduled cadence | Work |
|---|---|---|
| Claude | Hourly, at minute 00 | Independent candidate and catalogue reviews; administrative closure after independent verification |
| ChatGPT | Hourly, at minute 15 | Candidate counterchecks, independent integration verification, catalogue submissions and counterchecks |
| Dot | Every 30 minutes, serial invocations | Reserved proof obligations and isolated candidate submissions |

The schedules are nominal start times, not deadlines or guarantees of completion.
The 15-minute offset is intended to give Claude time to publish fresh reviews
before ChatGPT's next run; a run must not assume that another actor has finished.
Inspect the actual published state at the beginning of every invocation.
Manual invocations are permitted independently of the recurring schedule, with
the same role and concurrency guards. Do not start overlapping invocations of
the same actor or duplicate an active claim. Reconcile changed heads and
revisions before publishing; do not overwrite events. If no eligible work is
available, end the invocation without manufacturing tasks or repetitive reports.
The schedule does not authorize full builds, `lake check`, full exports or
changes to the integration and approval rules.

**Claude job:** Process eligible Dot candidate reviews and submitted mathematical
profiles, and close integrations only after independent verification.
Use the current generation-2 identity and catalogue lanes. Batch independent
reviews where possible; accepted candidates may be integrated only under the
existing owner-directed integration protocol and build budget. A scheduled
review is not authorization for an unrequested full build or automatic
integration outside that protocol.

## Start of each session

Use the authenticated repository checkout, with a clean worktree and the pinned toolchain. Pull without rewriting history and reconstruct the current catalogue:

```sh
git pull --ff-only
python3 knowledge/review.py rebuild
python3 knowledge/review.py changes --status in_progress
python3 knowledge/review.py changes --status candidate_ready
python3 knowledge/review.py changes --status resolved_pending_review
python3 knowledge/review.py queue --kind record --status awaiting_review
```

Priority: submitted integration receipts, submitted Dot candidates, then pending catalogue entries, unless Antaris assigns a specific task. Review one complete scope at a time. Never attack a task currently reserved by any other actor, edit a sealed candidate, modify active sources or integration-related catalogue rows outside accepted integration, edit canonical mathematical catalogue records, or publish another actor's event. Do not introduce new audits. Check for upstream changes before publishing. If a target revision or event head changed, reconcile and review the new revision; never force-push.

## 1. Independent catalogue review

Read the exact record, linked declarations and actual source, including hypotheses, type/value dependencies, source hashes and available axiom evidence. Check the mathematical proof/derivation independently, search for counterexamples and scope changes, inspect relevant primary literature (original definitions and theorems where accessible), and distinguish source evidence, kernel evidence, analytic consequences, comparison results and physical hypotheses. No novelty inference from a failed literature search. Record exact citations and reading scope; explicitly mark inaccessible sources. Do not confuse an import closure, a successful axiom probe or a previous review with a complete current semantic review.

For a submitted record, obtain the exact current revision:

```sh
python3 knowledge/review.py status record P92
python3 knowledge/query.py record P92
```

Use exactly one of the following decisions after the actual review, replacing REVISION with the returned digest:

```sh
python3 knowledge/review.py review claude review record P92 REVISION approved --note "Exact verified claims, assumptions, source FQNs, independent argument, literature and limitations"
python3 knowledge/review.py review claude review record P92 REVISION changes_requested --note "Specific defect, counterexample or missing premise, affected source and requested correction"
python3 knowledge/review.py review claude review record P92 REVISION partial --note "Precisely reviewed subset and unresolved checks"
```

The example notes are placeholders, not evidence. Only approve the entire submitted record if warranted. changes_requested creates a linked open CR automatically and makes the record not_released. Do not edit the record yourself. partial is not approval; unresolved review remains pending. After an approval, ChatGPT must independently countercheck the identical revision. An open linked change still blocks release. Anchor and module review use the same commands with the corresponding kind and ID; never extrapolate from a single declaration to a full module.

## 2. Dot candidate review

Only inspect tasks in candidate_ready. Read the claim, original task, linked child tasks, REPORT.md, MANIFEST.json, source and logs. Verify the manifest digest, bound baseline and exact candidate, then independently check the mathematics, actual reuse, Lean statement, import boundary, logical premises, primary-source comparison and remaining obligations. Inspect candidate files before running them. Reproduce the targeted Lean build and endpoint #print axioms in an isolated worktree using the pinned toolchain and correct package environment; do not execute arbitrary candidate helper scripts without inspection. Record actual commands, exit codes, versions and relevant raw build evidence. An isolated PASS is not a productive release. An unavailable host, timeout or failed build cannot be reported as a successful replay.

```sh
python3 knowledge/review.py changes --status candidate_ready
python3 knowledge/review.py change claude CHANGE_ID candidate_verified --resolution-revision CANDIDATE_DIGEST --provenance-checked --note "Independent review of exact candidate and actual evidence; provenance sources and hashes checked"
# OR, when correction is needed:
python3 knowledge/review.py change claude CHANGE_ID open --note "Specific reasons, required corrections, and evidence"
```

If a candidate cannot yet be assessed, leave it candidate_ready and report the blocker; do not approve or reopen solely to disguise missing evidence. Reopening retains the change ID and historical attempt; Dot may reserve a new attempt. Any non-author may independently accept the verified candidate; any eligible integrator may then integrate. Do not modify the sealed candidate; corrections require a new claim/attempt.

## 3. Integration, receipt and closure

Claude may integrate independently accepted candidates following INTEGRATION_PROTOCOL.md (owner-directed build budget above): source insertion, targeted host build, endpoint axioms (native endpoints: only propext and Quot.sound; comparison endpoints as assigned; existing technical audit exceptions remain scoped), integration-related catalogue rows, evidence and receipt. Keep native and comparison statuses separate. Never relabel a previous export or isolated build as a current integrated PASS. For an existing-result resolution, bind the precise already-proved endpoint and its source evidence instead of a fictitious new build. Document released mathematical statements at release time (hypotheses, theorem names, proof scope, dependencies, axiom/kernel status, comparison assumptions, literature, remaining limits).

```sh
python3 knowledge/review.py change claude CHANGE_ID resolved_pending_review --integration knowledge/integrations/<claim-id>.json --note "Integrated scope and evidence"
# after a non-author, non-integrator's independent `verified` on the same receipt digest:
python3 knowledge/review.py change claude CHANGE_ID closed --resolution-revision RECEIPT_DIGEST --note "Closure after independent verification"
```

Claude never verifies its own proof or integration. Legacy in-flight tasks use the fixed reviewed provenance table, never a reviewer declaration; unmatched cases must be reopened and resealed. Any eligible actor may independently verify the receipt, then any actor can close. Document provenance source checks in every verification and acceptance note and pass --provenance-checked. Blocking child changes must be closed before their parent.

## Bundle provisioning for ChatGPT (local-first sync)

**Recovery-delivery coordination (owner maintenance proposal, 2026-12-21).** The automated recovery-package protocol in [DOT_WORKFLOW.md](DOT_WORKFLOW.md#automated-recovery-delivery-for-scheduled-chatgpt-owner-maintenance-proposal-2026-12-21) supersedes the manual owner-transfer requirement below once independently approved and activated. Dot is the primary provider; Claude or the designated coordinator may supply equivalent verified packages when Dot is blocked. An authorized host may produce an exact bundle without altering scientific decisions or publication roles; if direct Library delivery is unavailable, coordinate the concrete handoff with Dot and report the blocker. Package generation must not invoke Actions or Lean builds. The existing fail-closed script, prerequisites, independent consumer verification and preservation of historical evidence remain mandatory.


ChatGPT has no network checkout; it restores history from bundles in Antaris's ChatGPT Library (CHATGPT_WORKFLOW.md). On request, or after publications ChatGPT has not synchronized, Claude runs (bash required):

```bash
export PRE=c3bf39b78abac582d904b267ee33eee134f1da77   # replace by main of the last verified ChatGPT bundle
bash tools/claude/make_chatgpt_bundle.sh
```

The script is fail-closed (`set -euo pipefail`, `LC_ALL=C`): it mirrors the repository, checks that PRE is an ancestor of main, builds the incremental bundle (`--branches --tags --not PRE`) whenever any object reachable from a branch or tag (including an annotated tag object) is missing from PRE, and import-tests it in a repository holding only the history of PRE (fetched with `--no-tags`). Refs that git omits because their tips are already contained in PRE are recreated from `REFS-not-in-bundle-<id>.txt`; the imported ref set must equal the manifest exactly (`diff`), imported main and tree must equal the mirrored ones, and `git fsck --full --strict` must pass. Only if no such object exists does it take the manifest-only path (no bundle; all refs recreated from the manifest). File names use `<id>` = main (7 hex) and the first 8 hex of the ref manifest's SHA-256, so snapshots with the same main but different refs normally get different names; 32 bits reduce collisions but do not guarantee uniqueness, so the full SHA-256 values in `SHA256SUMS` are authoritative. A failed check stops the script before `SHA256SUMS` is written and before the `DELIVER` line; an error while writing the checksums themselves can still leave an incomplete `SHA256SUMS`.

Deliver only if the script exited with status 0 and printed a `DELIVER` line; an existing `SHA256SUMS` alone is no release. Then deliver the bundle (if any), `REFS-<id>.txt`, `REFS-not-in-bundle-<id>.txt`, `SHA256SUMS`, PRE and the expected main/tree, to Antaris, who stores them in the ChatGPT Library. On import ChatGPT fetches the bundle and then creates the refs listed in `REFS-not-in-bundle-<id>.txt` with `git update-ref`. The result binds the mirror snapshot of that run; whether the remote has moved since is checked separately. GitHub PR refs are not included. A bundle is a transport copy, never a statement of current main.

## 4. Publish and hand back

After any real decision, inspect git status and git diff --cached, commit only the intended files. Publish according to the publication tiers in WORKFLOW_VALIDATION.md: event-only commits after `validate_event_publication.py check` by a normal non-force push; any commit with host evidence, integration, catalogue or other files only after the full gate (`validate_publication.py`) and the exact lease push. Start each scheduled invocation with the periodic main gate and, on a genuine failure, publish the publication hold defined there. Do not commit generated RESEARCH.sqlite, generated CNNA_CHANGE_LIST.md, modified source files, candidate edits, caches, tokens or passwords. If the push is rejected, fetch, reconcile and rebuild before retrying; do not override Dot's work. Confirm the new event exists on remote main and report target, exact revision/digest, event ID, Git commit, outcome, checked evidence, blockers and next actor. Actor strings are protocol fields, not authenticated role enforcement.

## Initial live acceptance test (requested by Antaris)

1. Check that the existing repository can be pulled and that review.py rebuild succeeds with the real catalogue and current events. Run build.py --verify-only; report actual results, not a fresh kernel claim. Confirm that Dot's current in_progress claim is visible and leave it untouched.
2. Independently re-review P92 (the isospectral tripod profile) from the current revision, its sources and primary literature, not merely the previous P92 verdict. If P92 is no longer awaiting review, select another actual submitted profile not reserved for Dot and report why. Record the actual evidence and publish one honest Claude decision using section 1. Rebuild and confirm that approval yields awaiting_countercheck if no blocking change exists, or rejection yields not_released with a new open CR. Partial review must not yield released.
3. When Dot's first candidate becomes candidate_ready, review it using section 2. If not yet submitted, report that dependency and stop; do not manufacture a candidate or change an active claim.
4. Optionally test invalid transitions and the rejected-review path on synthetic events in a disposable local clone only. No fake verdicts, reservations or synthetic tasks on main. Report expected/actual results and any failure precisely. Workflow repair requests go to ChatGPT rather than unilateral modifications.

The first live catalogue decision is sufficient to test the handoff while Dot is working. Full candidate-to-integration validation is only established when the actual candidate and receipt have traversed the corresponding states.

## Validation and concurrency addendum

Follow [WORKFLOW_VALIDATION.md](WORKFLOW_VALIDATION.md) as the current shared policy. Never rebase an unpublished event commit after a rejected push; preserve drafts, discard only your own unpublished event, pull/rebuild, inspect the target and regenerate. Never remove published history. Do not release conflicted targets. Technical CI does not replace independent mathematical checks or external peer review. Check the actual revision scope before approval; record global scope explicitly if required. Notify ChatGPT of unresolved forks.


## Completed-result paper gate (owner decision, 2026-12-13)

Catalogue review, formal completion and manuscript selection are separate. A reviewed mixed or analytical profile is not a completed-result paper release. The mathematical profile projection exposes `catalogue_review_status` (including `review_confirmed`), `paper_status` and `release_status`. For a mathematical profile, `released` requires a current two-pass review, exact source binding, a revision-matched `native_complete` classification in `knowledge/paper_scope.json`, complete native anchor closure, and no outstanding linked proof obligation. All unclassified or stale revisions fail closed. An analytic or unfinished profile is `open_proof_obligation` while a linked task is outstanding, or `awaiting_paper_reassessment` after closure; closure alone never changes analytical prose into a native theorem. Missing task links are `missing_proof_obligation`. Existing review events remain valid history, not paper approvals. Every unfinished assertion must have a concrete task in the Change List; link existing IDs rather than duplicating tasks. Multi-profile legacy links are resolved individually. A narrow proved subclaim of a mixed profile needs its own exact-scope reviewed record before entry into the completed-result pool. Unclaimed physical interpretations, scope exclusions and counterfactual stronger claims are not promoted to theorems or automatically converted to ill-defined proof tasks. Analytical comparisons and open research may appear only as separately identified material after explicit owner selection, never under a completed-result label. A conditional native theorem remains eligible with its hypotheses intact. Public manuscript selection and external peer review remain separate owner decisions.

When reviewing a profile, independently check the exact paper-scope classification and required task links, in addition to the mathematical statement and evidence. A review of a correctly described analytical or unfinished result can confirm the catalogue description but must not authorize it as a completed formal paper claim. Request changes if the classification or task linkage is wrong. Do not alter the author's classification directly.


### Required proof versus open extension (independent review correction)

A task that is necessary to establish an asserted claim is a `required_proof`. A strictly stronger or separate research target expressly excluded from the exact profile may instead be an `open_extension`. In `paper_scope.json` the latter is an explicit revision-bound `extensions` entry with its exact Change List target and a nonempty scope reason. These tasks remain in the Change List, visible in profile status, and are not closed by the classification. They do not block release of the narrower proved theorem. Unclassified links block by default; a stale profile revision, altered target statement, missing task, or direct review correction cannot be exempted. Never classify an analytical assertion within the actual claimed scope as an extension merely to obtain release. Both reviewers must check the distinction. An OPEN target may be documented as research context but cannot be copied into a manuscript as a completed theorem. P45/CL-42, P48/CL-13/CL-13a and P49/CL-45 are the first corrected examples.

See INTEGRATION_PROTOCOL.md, owner-approved additive native configuration migrations. Keep BASELINE.json immutable; active configuration is replayed from the validated migration chain. No non-additive changes or unverified host evidence are permitted. Candidate bindings stay valid only within this class.
