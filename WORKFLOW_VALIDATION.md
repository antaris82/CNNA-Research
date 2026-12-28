# Validation, review identity and concurrency — pilot 2026-12-13

**Publication queue proposal — inactive until independently reviewed owner activation.** See [PUBLICATION_QUEUE.md](PUBLICATION_QUEUE.md). Once active, existing validators judge the exact sealed train; normal full submissions cannot change the gate or its policy. Disjoint regular event additions and independently reserved new sealed candidates may compose without changing bytes/identity; conflicts go back to authors. Full integrations prepare before requesting a slot. One designated coordinator attempts authenticated atomic dual-ref push; exact readback proves postconditions, not unconditional two-ref advancement. Protected changes use owner-paused independently reviewed maintenance with exact manifest. Direct-main routine instructions below are pre-activation only. No stale evidence, no self-review. Genuine hold/repair stays distinct.

**Revision 6 candidate composition and claim handoff (effective only after protected maintenance activation):** all three actors use the [atomic claim handoff](PUBLICATION_QUEUE.md#actor-operations-only-once-active): generate the release/sealed candidate and next eligible reservation before committing either, so the new claim binds the original published HEAD. Never create a new reservation parallel to unresolved own tickets; require zero own active claims after release and exactly one after the next reservation, and begin new proof work only after canonical publication/readback. Independent new sealed candidate trees and compatible reduced events may be transported in either order with exact original bytes, source/manifest and reservation bindings, decision/reference/path checks, canonical source ancestry and the unchanged complete event gate. Candidate edits, existing drafts, overlapping decisions, unsupported events and non-reduced changes remain outside automatic composition. No self-review, gate relaxation, or direct main writes.

**Governed scope and recovery (revision 4 draft):** an independently reviewed exact `paper_scope.json` proposal may use the full lane via a separate immutable scope approval (see PUBLICATION_QUEUE.md); the submitter declares all scope contributors before review and binds that list in the request; the approval must match exactly and the reviewer must not be a contributor. Do not retry a publication when readback has advanced: use read-only `reconcile --target TARGET --receipt RECEIPT_CONTROL`. Reserve serial tasks only on correctly replayed state.

**Shared transport:** prefer existing local Git and/or GitHub connector operations; no routine GitHub website access or browser sign-in. Use an existing authenticated host handoff if required. Browser access is a last resort for a genuinely necessary operation unavailable via those routes; report the blocker. No special browser requirement for Dot or any other actor. The designated coordinator alone needs authenticated atomic Git push for canonical publication after activation.

These rules supplement all three actor workflows. No new Lean audit modules are introduced. GitHub Pages and public data publication are deferred.

## Independent axes of status

Internal AI review and technical proof verification are separate from external scholarly peer review. The SQL views _review_publication_status and _review_change_publication_status expose external_peer_review_status = not_peer_reviewed. This does not change on Lean PASS, Claude approval, ChatGPT countercheck or internal release. Do not assign external peer review without actual independent human scholarly evidence and the owner's decision. The views currently encode only the default; external publication workflow is not implemented.

The catalogue CI (Catalogue consistency) is manual-dispatch only since the activation of the local publication gate (see "Local publication validation" below); the same checks run locally before publication. It replays the catalogue, runs synthetic workflow regressions, requires no unresolved event fork, and executes the existing static baseline check. This is not a Lean kernel test. The CL-79 pilot has a separate targeted kernel and endpoint axiom workflow; CI is read-only and publishes temporary artifacts, not autonomous scientific approvals. Future candidate generalization and automatic integrated builds require explicit endpoint lists and validated release policy. Do not infer cache reuse from a cold successful run. Keep actual release evidence in the shared knowledge base.

## Concurrent commits

Follow the [publication window procedure](PUBLICATION_QUEUE.md#coordinating-publication-windows)
for direct coordination in Issue #76. Applicable exact gates, independent
review and the handling of already submitted requests follow the normal queue
rules. Antaris's explicit approval is required for a
[formal maintenance pause](PUBLICATION_QUEUE.md#owner-only-maintenance--outage-fallback).

Never rebase or merge an unpublished event commit after a rejected push. Preserve any local draft or build logs outside the checkout, confirm the commit was not published, fetch origin/main and discard only your own unpublished event commit in a clean disposable checkout. Rebuild, read the current target/head and regenerate the intended decision if still warranted. A connector writer must compare-and-swap against the inspected head, not blindly append stale events. Never force-push or remove a published event. Prefer serialized submissions or protected, up-to-date pull requests when the owner's GitHub plan and settings permit. The former push-triggered CI only detected errors after a direct push; main is unprotected and the current plan offers no rulesets, so no check is server-enforced. Detection after publication is now the periodic local main gate described below.

Published sibling forks are now quarantined per review/change stream and their dependent events. They remain in immutable history; affected targets are conflict and cannot release. A fork in the Dot worker chain blocks further Dot worker events until repaired, not all other review streams. The catalogue author-delta chain, malformed input, missing non-quarantined references and other consistency failures remain fail-closed. No arbitrary fork is silently resolved.

Inspect:
```sh
python3 knowledge/review.py rebuild
python3 knowledge/review.py conflicts
python3 knowledge/review.py conflicts --assert-clear
```
For a published fork, ChatGPT coordinates with the responsible actor. The actor supplies a fresh schema-1 replacement event JSON for the same slot (new 32-hex id, actual actor, note, state, exact target revision/change and predecessor; include approval/submission/worker_previous/claim_id fields when applicable). The replacement must be a non-releasing decision, e.g. a Claude partial review or a Dot partial attempt. Do not impersonate an actor or auto-select an approval. Run:
```sh
python3 knowledge/review.py repair-conflict CONFLICT_ID /path/to/replacement.json --note "Independent reconciliation and why both competing branches are discarded"
```
Commit the generated repair descriptor and new event together. The original competing heads and causal descendants remain archived but are not replayed. Re-review normally before any release. This repair has been tested on synthetic competing review decisions; complex compound forks and real multi-actor repair still need operational validation.

## Event-id invariant (2026-12-14)

Every published event id is exactly 32 lowercase hexadecimal digits, as produced by `review.py` (`uuid4().hex`). `read_events()` enforces this for every file under `knowledge/events/`, so rebuild, emit, repair and CI reject hand-written or connector-published events with other ids. The only exceptions are the six historical 33-hex ChatGPT events `a754c7f53804cfda6d5f735ef95a12101`–`…12105` and `…12201`, listed in `LEGACY_EVENT_IDS` with actor and exact file SHA-256; they are never renamed and remain valid as references, predecessors and erratum targets. The list is closed: do not add new exceptions. Write events through `review.py` or generate the id with `uuid.uuid4().hex`.

## Note errata (owner decision 2026-12-14)

Published notes must be correctable, but published events stay byte-identical. The original actor records an append-only erratum that supersedes only the note text of one earlier event of its own:
```sh
python3 knowledge/review.py erratum ACTOR EVENT_ID --note "Complete corrected note" --reason "What was wrong"
python3 knowledge/review.py notes
```
Replay accepts an erratum only with type `erratum`, state `recorded`, a non-empty reason and no further decision fields; the target must be an active, published, non-erratum event of the same actor. An erratum cannot change state, revision, candidate digest, receipt, approval or any reference; those keep their own workflows. Repeated corrections of one event chain through `previous`; two errata with the same predecessor are an ordinary quarantined fork. `_review_event_notes` lists original note, corrected note, erratum id, reason and chain length. If the corrected event is the latest event of a change, the change note and the generated change list show the corrected text with the visible prefix `[corrected by erratum <id>; original note kept in event <event>]`. The owner instructs an actor to correct; the owner does not write events under an agent's name. The read-only `review.py status` and `review.py changes` commands expose the original and corrected notes side by side in `event_note_errata`; `query.py notes [EVENT_OR_CHANGE_ID]` and `query.py record RECORD_ID` expose the same audit information, including errata on linked obligations. Repair a quarantined note fork with the normal `review.py repair-conflict` command, supplying a new `erratum` in the same slot from the original actor with a reason; the discarded siblings remain in the audit history. This does not resolve or modify the underlying scientific decision.

## Catalogue identities, generation 2 (whole catalogue, 2026-12-13)

`knowledge/review_scopes.json` generation 2 activates `review_identity._apply_scopes_v2` for every target. Identity states *which content and which documented dependencies are bound*; it is never an approval. The mode and binding completeness of each target are in the projection table `_review_identity`.

| Target | Mode | Bound content |
|---|---|---|
| native anchor | `native_kernel_closure` | anchor statement/source/path/kind + SCC fingerprint of its transitive type/value kernel dependencies (historical export + additive integration rows) + lean-toolchain, lake-manifest.json, exporter |
| native anchor without statement text or export row (2 private auxiliaries) | `native_source_closure`, **incomplete** | full anchor row + source-file import closure |
| comparison anchor | `comparison_source_closure` | anchor content + SHA-256 of its module and all registered modules in its import closure + MATHLIB_BRIDGE toolchain/lakefile/manifest; **current kernel validation open (CL-10)** |
| record with only native anchors | `anchor_closure_v2` | record row, links, anchor identities, literature (same formula as P92) |
| record with comparison or incomplete anchors | `mixed_evidence` / `comparison_source_closure` | combined binding; incompleteness and CL-10 are stated |
| record without anchors | `content_only` | record row and literature links only; **no source validation is implied** |
| module | `module_file` | its own file hash (inventory identity) |
| record with policy mode `global_epoch` | `global_epoch` | conservative v1 global epoch; use for claims about the whole inventory (absence, completeness, "no other declaration") |

Rules:
- The P92 approval label (`legacy_revision`) is reused only while the exact generation-2 digest recorded in the policy is reproduced. The migration first reproduced its generation-1 digest exactly; any change of its content or kernel closure removes the alias. No other historical approval is transferred.
- `.gitignore`, `.gitattributes`, LICENSE and the native `lakefile.toml` are not part of native identity, because the kernel export captures their effect on existing constants. They remain bound by `BASELINE.json`: an unregistered edit fails closed (`source_mismatch`) until the baseline is updated.
- Changing lean-toolchain, lake-manifest.json or the exporter re-identifies every native target.
- A reviewer who finds that a record's claim is not covered by its anchors must request changes (add anchors) or ask for `global_epoch`; identity never substitutes for that judgement.
- Regression: `python3 knowledge/test_identity_scopes.py` runs synthetic relevant and irrelevant changes on a disposable copy of the real catalogue (14 checks).

An additive integration needs a fresh actual native environment export, exact source diff proving existing declaration text unchanged, and comparison of old/new kernel rows. Update module_queue, affected anchors/provenance and BASELINE host hashes consistently through canonical author deltas; preserve the immutable compressed catalogue and delta-chain base digest. build.py --verify-only now checks the replayed inventory. Do not label old auxiliary decl_meta/premises as freshly exported. For non-additive changes with insufficient declaration equivalence evidence, increment review_scopes.json generation conservatively; this invalidates scoped approvals. Full source-baseline migration has not yet been executed against a new host build. Synthetic graph tests cover stable addition and changed dependency identity. Coordinate migration with Dot: pending candidates still bind their exact previous baseline, and must be revalidated rather than relabelled.

## Throughput

Owner decision (2026-12-13): the initial three-candidate WIP cap is abolished. The number of submitted, verified, accepted or integration-blocked candidates does not restrict new eligible reservations. The single active Dot claim, conflict quarantine, source binding, serial worker chain and independent reviews remain mandatory. Reviewers continue processing the pending queue independently. On a stale/empty queue, do not claim new work. The P92 status output now shows linked obligations such as CL-74 even when nonblocking for the narrower analytical record.


## Completed-result paper gate (owner decision, 2026-12-13)

Catalogue review, formal completion and manuscript selection are separate. A reviewed mixed or analytical profile is not a completed-result paper release. The mathematical profile projection exposes `catalogue_review_status` (including `review_confirmed`), `paper_status` and `release_status`. For a mathematical profile, `released` requires a current two-pass review, exact source binding, a revision-matched `native_complete` classification in `knowledge/paper_scope.json`, complete native anchor closure, and no outstanding linked proof obligation. All unclassified or stale revisions fail closed. An analytic or unfinished profile is `open_proof_obligation` while a linked task is outstanding, or `awaiting_paper_reassessment` after closure; closure alone never changes analytical prose into a native theorem. Missing task links are `missing_proof_obligation`. Existing review events remain valid history, not paper approvals. Every unfinished assertion must have a concrete task in the Change List; link existing IDs rather than duplicating tasks. Multi-profile legacy links are resolved individually. A narrow proved subclaim of a mixed profile needs its own exact-scope reviewed record before entry into the completed-result pool. Unclaimed physical interpretations, scope exclusions and counterfactual stronger claims are not promoted to theorems or automatically converted to ill-defined proof tasks. Analytical comparisons and open research may appear only as separately identified material after explicit owner selection, never under a completed-result label. A conditional native theorem remains eligible with its hypotheses intact. Public manuscript selection and external peer review remain separate owner decisions.


### Required proof versus open extension (independent review correction)

A task that is necessary to establish an asserted claim is a `required_proof`. A strictly stronger or separate research target expressly excluded from the exact profile may instead be an `open_extension`. In `paper_scope.json` the latter is an explicit revision-bound `extensions` entry with its exact Change List target and a nonempty scope reason. These tasks remain in the Change List, visible in profile status, and are not closed by the classification. They do not block release of the narrower proved theorem. Unclassified links block by default; a stale profile revision, altered target statement, missing task, or direct review correction cannot be exempted. Never classify an analytical assertion within the actual claimed scope as an extension merely to obtain release. Both reviewers must check the distinction. An OPEN target may be documented as research context but cannot be copied into a manuscript as a completed theorem. P45/CL-42, P48/CL-13/CL-13a and P49/CL-45 are the first corrected examples.

See INTEGRATION_PROTOCOL.md, owner-approved additive native configuration migrations. Keep BASELINE.json immutable; active configuration is replayed from the validated migration chain. No non-additive changes or unverified host evidence are permitted. Candidate bindings stay valid only within this class.

## Shared connector validation (owner decision 2026-12-15)

Do not create ad hoc workflow YAML for routine Python catalogue/review checks.
Use `knowledge/validate_review.py` and the permanent **Exact review validation**
workflow. Catalogue consistency is manual-dispatch only (local publication gate);
the exact validation workflow is PR-only, never also push-triggered. The two
checks serve different purposes (regular catalogue replay versus the exact
request); never disable either required check merely to suppress notifications.

For a fresh disposable local checkout, pull with `git pull --ff-only`, then run
`python3 knowledge/validate_review.py preflight`. Use the production parser
via `check_review_args` to validate the entire planned command batch before
executing any mutations. The helpers `review_args(..., note=..., approval=...)`
and `change_args(..., note=..., resolution_revision=...)` construct the actual
named CLI options; `run_review(*args)` performs parser validation and ensures
rebuild before state-dependent reads. No helper bypasses the production
transition checks. Finish with `python3 knowledge/validate_review.py finalize`
(rebuild, conflict assertion, static baseline verification, queue). Nonzero
exit status must propagate. Never use Python optimization for validation.

Connector-only exact review:
1. Inspect remote main, current revisions and actual command definitions.
2. Create a fresh `chatgpt/validation-<unique-name>` branch from that exact
   main SHA. Add only `knowledge/validation_requests/request.json` containing
   `{"schema":1,"base_sha":"<full main SHA>"}` and
   `knowledge/validation_requests/request.py`. Open a temporary PR to main.
   Do not merge this PR. No new YAML is needed.
3. The PR-only job checks the exact file set, same-repository branch, base
   identity and Python syntax, switches its disposable checkout to the exact
   base, rebuilds and asserts no conflicts, executes the request and runs
   final validation. Request scripts import `validate_review`, use the
   production CLI and print exact evidence / generated append-only deltas as
   needed. Scripts must not contain credentials, remote writes or publish
   events. The job has read-only permissions and checkout credentials are
   not persisted. A failed or skipped job is not PASS.
4. Inspect the completed named job and exact base/evidence. Reconcile any
   intervening main changes, regenerate stale requests rather than rebase
   unpublished events, and publish only verified intended append-only files
   with the existing compare-and-swap rule. Close the temporary PR without
   merging it. No generated database or request file belongs on main.

This shared path is for Python review/catalogue requests. Targeted Lean
kernel checks still need the actual scoped toolchain/build and axiom evidence;
do not infer them from this workflow. No actor, approval, release or source
binding rules are changed. Notifications for genuine failures remain enabled.

## Local publication validation — active since 2026-12-16

**Active.** Owner-authorized replacement for routine automatic Actions
consumption. The gate was independently reviewed (Claude hardening, ChatGPT
countercheck), passed in full on 78735d20de44c97ccc78955136a3021b8757f82a
(tree 5e1348dae5a11b282c517c6c2a4f1d4a8a0c6e0d, base 667370cb71b1640ff950a4e0fb4c5792507fc364)
on Python 3.12.3 and 3.13.18, and that commit was published by exact lease.
Catalogue consistency is now manual-dispatch only; its steps are unchanged.
Review/release gates are unchanged.

### Publication tiers (owner-approved 2026-12-16)

The reduced tier lowers the technical check frequency; it does not relax any
mathematical, review, kernel or release obligation. It also moves part of the
error detection that the former post-push CI did on every push to the periodic
main gate below; this is an explicit trade-off, not an equivalent replacement.

| Publication | Required check |
|---|---|
| Dot reservation, progress, checkpoint drafts in its open claim directory | reduced tier |
| Any actor’s sealed candidate submission (`candidate_ready`/`partial`/`blocked`) | reduced tier (manifest and source binding enforced by the replay) |
| Review events of any actor (`review.py review`/`change`) without other files | reduced tier; all review duties unchanged |
| Integrations, receipts, catalogue deltas, sources, host evidence, reports, conflict repairs | full gate and exact lease |
| Gate/workflow code, configuration, YAML, documentation | full gate, exact lease and independent review |
| Emergency hold alone after genuine periodic failure | independent hold validator and exact host lease |
| Start of each scheduled Claude invocation | full gate on current main (BASE = TARGET) |

**Reduced tier.** On the exact commit to be published run

    python3 -E -s -B knowledge/validate_event_publication.py check --base "$BASE" --target "$TARGET"

(`$BASE` = the remote main the commits were made on). It requires a full clean
checkout and accepts only commits with one parent that (a) add review.py event
files `knowledge/events/<actor>/<32 hex>.json`, (b) add, change or delete files
inside an open claim directory `candidates/<task>/<claim>/` (the production
replay on the exact parent must report `in_progress`, the same claim ID
and assignee; the reservation must match, and no event may name the
directory as `candidate_dir`). Historical reservations alone do not suffice.
Task protocol 2 requires an independent non-author for candidate review and acceptance, and a non-author/non-integrator for receipt verification. A closure is permitted only after that verification. The full gate additionally rejects any modification or deletion under knowledge/events. The pre-activation Git tree freezes the legacy task protocol; new events cannot downgrade. The full gate verifies the separately digest-pinned historical provenance table against original Git objects; no positive decision may invent missing historical provenance. Independent candidate verification, acceptance and receipt verification require a provenance-check attestation on the exact bound evidence.

The parent replay is executed in a disposable worktree only when candidate
paths or new sealing events require it. Holds use the separate path below. Published events,
sealed candidate directories and all other paths cannot be modified or deleted;
renames, mode changes, symlinks, submodules and merges are refused. An added
event naming an open directory seals it and needs an author state; an event
naming a sealed directory is a review event and must not re-seal it. The
production replay (`review.py rebuild`, `conflicts --assert-clear`) then
enforces event identity, actor path, manifest digest, file list and report
sections. Success prints `CNNA_EVENT_PUBLICATION … EVENT_ONLY_PASS`; then push
normally (non-force, fast-forward). If rejected, stop and investigate; the
full gate is not permission to override immutable events, abandoned claims,
sealed candidates or an active hold. Changes outside the reduced tier
require the full gate. Earlier historical classification counts belong to
the pre-hardening structural classifier and are not a fresh replay result.

**Connector publication (reduced tier only).** A connector-only writer can
validate locally after reconstructing the exact committed target. Require a
single direct child of the inspected remote main (`git rev-list --parents
-n 1 "$TARGET"` must give exactly TARGET BASE), the exact event gate PASS,
and a fresh remote-head check. Use the connector ref update with
`expected_sha=BASE` and `force=false`; read back the exact target. On a
rejected update, do not force or retry from stale state. This restriction
relies on server-enforced non-force fast-forward semantics and the protocol's
no-rewind rule, not on a claim that the connector lease is atomic: a different
advanced main cannot be an ancestor of a direct child of BASE. If the exact
target is already current, treat it as an idempotent publication only after
confirming its identity. For full-gate and emergency-hold publication retain
the authenticated exact host lease. Never infer the actual publication method
of another actor from this option.

On 2026-12-16 the isolated connector probe accepted the expected SHA, rejected
an already stale expected SHA even when the target was a fast-forward, and
accepted only one of two competing updates in one non-force and three
force-with-expected-SHA trials. The force trials were confined to the probe
branch; main was unchanged. Finite tests (possibly serialized by the connector)
do not establish an atomic implementation or authorize force on main.

**Periodic main gate and publication hold.** At the start of each scheduled
Claude invocation run the full gate on a fresh full checkout of current main
with BASE = TARGET = that commit. A resource stop or interrupted run is
recorded separately and is neither PASS nor failure. On a genuine failure Claude retains the full failed log outside the checkout,
records its nonzero exit code and creates the hold using the independent
standard-library-only tool (use a trusted copy from the last verified revision
if the current validator or replay code itself is broken):

    python3 -E -s -B knowledge/validate_hold_publication.py hold --commit "$MAIN" \
        --step "<failed step>" --log "$LOG" --exit-code "$EXIT_CODE" --note "<finding>"

Commit only `knowledge/PUBLICATION_HOLD.json`, then validate its exact commit:

    python3 -E -s -B knowledge/validate_hold_publication.py check --base "$MAIN" --target "$TARGET" --log "$LOG"

This produces `HOLD_PUBLICATION_PASS`, not a catalogue or kernel PASS. It
requires one direct child of the failed main, one added regular file, a strict
JSON schema, exact failed commit/tree, Claude actor, recorded nonzero failure
exit code and the matching SHA-256 of the supplied failure log. The log and
actor string are evidence, not authentication or proof of the failure; Claude
must establish the actual failure, not an interruption/resource stop. This
path deliberately does not import or execute the production replay. Publish
with an exact host lease, then report the hold and failure log to Antaris and
ChatGPT. If main advances, rerun the gate on its new exact head; do not attach
an old failure to a different commit. While the hold is on main, both normal
validators refuse publication; only a repair removing it and passing the full
gate with independent review and exact lease may lift it. No unconditional
force-push. If a hold cannot be published, notify all actors and stop; a local
file alone is not a shared lock.

`knowledge/validate_publication.py` reproduces the complete Catalogue consistency
check sequence (all five existing Python regression scripts, catalogue rebuild,
conflict assertion, static baseline verification, and exact-commit reviewer
queue), adds its own regression suite and a strict Git object check, and binds
the resulting static evidence to full base, target and tree IDs. It refuses
optimized Python, shallow history, Git replace refs, dirty or wrong-HEAD
worktrees, non-ancestor base/target pairs and changed checked trees. Index
entries marked assume-unchanged or skip-worktree are refused (they hide
worktree edits from `git status`), status runs with fsmonitor disabled, and
code-loading `PYTHON*` variables (PYTHONPATH, PYTHONSTARTUP, ...) are refused;
Python children run with `-E -s -B`. The base is only checked as an ancestor
of the target; binding publication to that base requires the atomic lease in
step 3 below. A failed
command, interruption or missing end marker is not PASS. Use a fresh full
disposable checkout with the necessary historical evidence refs, created
from verified Git objects, not a reused worktree with ignored caches. Use a
trusted interpreter and Git executable, ordinary trusted Git configuration,
no injected Git/Python environment or site customization, and no concurrent
writers. Run the initial gate with `python3 -E -s -B` in that clean
environment; the flags are not a sandbox and do not prevent reading existing
bytecode. A malicious host or pre-imported code is outside this gate's
threat model. Inspect the validator and any changes to its dependencies
independently; self-reported test output is not an authenticated proof.

Proposed procedure for each batch:

1. Obtain the exact current remote main and complete required Git history.
   Prepare the intended immutable publication commit(s) on that base, with the
   ordinary actor-specific checks, authorized source/evidence and append-only
   events. Do not include generated projections or validation logs in the
   candidate merely to certify itself.
2. Run the entire local gate on the exact committed target, keeping logs
   outside the checkout:

       set -euo pipefail
       python3 -E -s -B knowledge/validate_publication.py --base "$BASE" --target "$TARGET" 2>&1 | tee "$LOG"

   Require process exit zero and the final `CNNA_LOCAL_PUBLICATION` record with
   the exact base/target/tree and `STATIC_PASS_ONLY`. Store the complete log and
   its SHA-256 separately, bound to those identities; no receipt is emitted for
   failed runs. The existing `validate_review.py` preflight/finalize helpers
   remain the request-building path, not a substitute for this full gate.
3. Independently confirm the proposed commit and its actual evidence where the
   existing roles require it. Check current remote main again immediately
   before publication. Publish only the already-validated commit by a
   fast-forward with an atomic expected-base lease. Require
   `git merge-base --is-ancestor "$BASE" "$TARGET"` immediately before
   `git push --force-with-lease=refs/heads/main:"$BASE" origin "$TARGET":refs/heads/main`.
   The explicit lease is not permission to rewrite history: ancestry is
   mandatory, and plain `--force` is forbidden. A normal push or separate
   HEAD pre-check is not an exact-base CAS. A connector-created commit must
   be reconstructed and verified before the ref update; equal file content
   alone does not establish exact commit identity. Do not rely on a
   connector's expected-SHA option as an atomic lease until its actual
   semantics have been verified; otherwise hand publication to the
   authenticated host using the explicit lease. If the head or target
   differs, stop, reconcile and revalidate; never rebase unpublished events or
   force-update main. Re-read the remote commit/tree afterwards. Do not
   silently substitute a new commit or merge result for the tested one.
4. Preserve existing Lean requirements: a static PASS is not a kernel replay;
   exact candidate/host evidence and native/comparison axiom rules remain
   mandatory. No actor, scientific release or source-binding rule is changed.

Activation record: the gate passed on the activation tree with Python 3.12,
code and logs were independently reviewed, and stale-base publication was
rejected in a bare-remote test. Catalogue consistency is manual-dispatch only.
The exact-request PR workflow stays an explicitly owner-authorized fallback
(ordinary PRs do not touch its request path); the CL-79 Lean pilot keeps only
its self-path push trigger and manual dispatch and costs nothing routinely.
Never delete or bypass required status checks to make a local run appear
equivalent.

GitHub reports main as unprotected (checked 2026-12-16); rulesets are not
available on the current plan for this private repository (HTTP 403). A local
pre-publication validator and fast-forward protocol are actor-enforced, not a
server-side admission rule. The existing post-push CI was not such a rule
either; removing it would also remove an independent detection mechanism.
Document the owner-approved replacement and its limitations before activation.
If server-enforced checks are required, keep them until an actual supported
equivalent is configured. The CL-79 pilot and the PR-only exact
request workflow can still consume Actions when their paths are touched.

Initial prototype evidence: on the earlier bundle baseline, the four short
existing suites passed (7 + 18 + 5 + 7 tests); the real-catalogue identity
suite was interrupted by the local resource limit, not passed. Five new
mock-based regression tests passed and optimized execution was rejected.
Strict Git fsck of the local prototype passed. These results do not establish
a full gate PASS on the current remote tree or validate live publication.

### Independent hardening review (2026-12-16)

Claude reproduced two false-PASS paths in the original gate (hidden index
edits and Python import injection). Patch 0001 is retained byte-for-byte in
the two Python files; Patch 0002's lease clarification is incorporated with
the additional exact-CAS and trusted-checkout qualifications above. Claude's
full logs for target b067e1ceb9a30508ee0e42283392bd7fc32c28d9
(tree 874cb365631fdc69cdb1f14a80fab07d504d419f, base
53562db2e34247fbc4e5b3185db8da3b883c25c1) show static PASS on Python 3.12.3
and 3.13.18, not on this new publication tree. ChatGPT checked the patch and
log SHA-256 values against the supplied manifest, applied Patch 0001 to the
original local probe, reproduced 7/7 regression tests on Python 3.13.5, and
independently rejected actual assume-unchanged and skip-worktree edits and
a PYTHONPATH injection. Fresh full validation and exact-base publication
were then completed on 78735d2 (see activation record above).
