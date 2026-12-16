# Validation, review identity and concurrency — pilot 2026-12-13

These rules supplement all three actor workflows. No new Lean audit modules are introduced. GitHub Pages and public data publication are deferred.

## Independent axes of status

Internal AI review and technical proof verification are separate from external scholarly peer review. The SQL views _review_publication_status and _review_change_publication_status expose external_peer_review_status = not_peer_reviewed. This does not change on Lean PASS, Claude approval, ChatGPT countercheck or internal release. Do not assign external peer review without actual independent human scholarly evidence and the owner's decision. The views currently encode only the default; external publication workflow is not implemented.

The catalogue CI runs on every main push and pull request. It replays the catalogue, runs synthetic workflow regressions, requires no unresolved event fork, and executes the existing static baseline check. This is not a Lean kernel test. The CL-79 pilot has a separate targeted kernel and endpoint axiom workflow; CI is read-only and publishes temporary artifacts, not autonomous scientific approvals. Future candidate generalization and automatic integrated builds require explicit endpoint lists and validated release policy. Do not infer cache reuse from a cold successful run. Keep actual release evidence in the shared knowledge base.

## Concurrent commits

Never rebase or merge an unpublished event commit after a rejected push. Preserve any local draft or build logs outside the checkout, confirm the commit was not published, fetch origin/main and discard only your own unpublished event commit in a clean disposable checkout. Rebuild, read the current target/head and regenerate the intended decision if still warranted. A connector writer must compare-and-swap against the inspected head, not blindly append stale events. Never force-push or remove a published event. Prefer serialized submissions or protected, up-to-date pull requests when the owner's GitHub plan and settings permit. A push-triggered CI check detects errors after a direct push; it does not itself enforce branch protection.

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
workflow. Existing catalogue CI remains on main pushes and PRs targeting main;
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

## Scoped validation reuse — conservative reopen pilot (2026-12-16)

Schema 1 (arbitrary Python) retains exact-base validation. Only the typed
schema-2 operation ChatGPT reopens an integration_blocked candidate is
eligible for reuse. No claim, approval, acceptance, closure, integration,
catalogue mutation or paper release is included.

A validation-only branch adds only knowledge/validation_requests/request.json:
```json
{"schema":2,"operation":"reopen_integration_blocked","base_sha":"<40 hex>","target":"CL-27","latest":"<32 hex>","claim":"<32 hex>","candidate_digest":"<64 hex>","note":"<specific correction reasons>","evidence":{"knowledge/reports/<file>":"<64 hex SHA256>"}}
```
The existing Exact review validation job validates this typed manifest and
runs the production CLI on the pinned base, checks exactly one generated
ordinary reopen event and executes the full final gate. It emits
CNNA_SCOPED_REOPEN_RECEIPT. The PR is never merged. If the event's PR base
has advanced, the pinned base must be an ancestor of that base; the actual
validation still runs at the pinned base.

For reuse, retrieve the successful named Exact review validation run and
receipt for the exact request revision. Retrieve the **successful Catalogue
consistency push** run and CNNA_REOPEN_SCOPE for the target on the exact
current main SHA. Retrieve both complete recursive Git tree responses,
bound to the actual commit tree SHAs, and the Git comparison (merge base
must equal pinned base). Fetch each newly added allowed event blob with
its exact UTF-8 bytes. No truncated or missing evidence qualifies.

Construct packet.json with receipt, current (CNNA_REOPEN_SCOPE), head_sha,
comparison (Git comparison with base_commit.sha, merge_base_commit.sha and
status), base_tree and current_tree (complete recursive Git tree responses),
added_events (path -> exact UTF-8 contents). Execute the reviewed
`python3 knowledge/scoped_reopen.py packet.json` on an available Python
host. This is a pure verifier of actual trusted Git and CI reads, NOT an
authentication mechanism; self-reported packets, forged CI results,
unverified commit-tree bindings or ancestry are not evidence. Missing
retrieval or executable verification means stop or use the exact-base path.

The verifier allows only new unrelated Dot claim/submission events,
Claude candidate-verification events, and wholly new candidate directories
bound to an added submission. Every existing tracked path, mode, type
and blob must be identical. Relevant target, child or parent history,
source/toolchain/policy/evidence/catalogue/integration/repair changes,
unknown events, conflicts, unbound sources, ID collisions, missing bytes,
symlinks and unclassified additions fail closed. Current main's successful
full catalogue replay remains mandatory. All other cases require exact
validation, not a guessed read set.

Reason for the narrow scope: the fixed ChatGPT reopen changes only one
task from integration_blocked to open, clearing its resolution revision.
Both states are non-closed and not active claims. This transition is not
in the Dot worker chain. The allowed unrelated operations reserve another
task, submit its exact claim or verify its exact candidate; their local
transition guards and global active-claim guard do not distinguish these
two states of the reopened task. All relevant history and existing
tracked files are immutable. This is an operational argument about this
restricted transition, not a theorem about arbitrary replay or arbitrary
scripts; independent review is required.

Publish only the verified path and exact content by CAS as a new child of
expected_main. Recheck the actual current head before CAS; if it advanced,
retrieve its successful replay and repeat the scope check, not the original
request. Verify the resulting main commit and its catalogue replay;
close the validation PR without merging. Normal CI remains mandatory.
No scientific approval, Lean/axiom gate or release policy changes.
