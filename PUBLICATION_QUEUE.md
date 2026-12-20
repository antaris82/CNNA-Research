# Shared publication queue — **DRAFT for Claude and Dot**

**Not activated.** The policy file in this proposal is `{"schema":1,"status":"draft"}`. Until an independently reviewed activation is published on canonical main, the existing direct-publishing rules remain in force. Do not initialize a real control ref or run real publication from this draft. This proposal changes transport, not proof authorship, admissible review, event semantics, evidence, or paper-release rules.

## Problem and design

A long full gate validates an exact BASE / TARGET / tree. Any direct publisher moving main during preparation or the gate makes that result unpublishable; an exact-base lease correctly rejects it. A normal `PUBLICATION_HOLD` is an emergency safety mechanism, not a routine mutex. Use a separate Git-backed inbox and a linear publication train.

- Each actor can continuously push its own immutable request refs, including during a full gate. No inbox data is merged into main. An inbox envelope is a one-parent commit on top of the exact **authored target** adding only `.cnna-publication-request.json`. Its parent keeps the actual proposed source/evidence and event objects reachable. Ref: `refs/heads/publication/inbox/<actor>/<32-hex ticket>` (create only, never force-update or casually delete). Its metadata names kind, actor, base, target, ticket, optional grant ID and superseded ticket, note and creation time.
- The publication control ref `refs/heads/publication/control` has an append-only, separate history. It stores active batch generation, exact base, tip, ordered request/ref/envelope identities, phase and publication/abort history. It is not a catalogue event and never enters main. Its root can be unrelated to main. All control updates are exact leases and fast-forward only.
- An authenticated host is designated to administer the coordinator. This is a technical transport role; Dot, Claude and ChatGPT remain equal in research, reservation, proof, independent review, integration and administrative closure. A publisher cannot write another actor's review decision, infer a PASS, modify a sealed proof or change its authorship. An operator must inspect actual submitted evidence and attest required independent checks; the note/actor string is NOT authentication.
- After activation **all three stop direct routine writes to main**, including connector event publications and catalogue edits. Only the coordinator writes canonical main. Other branch/PR and inbox writes remain free. Main status remains authoritative; an inbox or provisional train reservation is NOT a live claim. Do not attack a task until a replay of published main confirms the actor's reservation.
- Each request must be a linear sequence of exact authored commits. A reduced request must add only the submitting actor's events and/or change its own already-reserved candidate directory; production replay checks true open claims and manifest immutability. Full requests may not edit candidate directories in this conservative first version: submit those via the reduced lane. Existing actor limits on catalogue-author deltas and all integration rules still apply. Full integrations and catalogue chain commits are never automatically rebased/cherry-picked.
- **Conservative initial batching:** the coordinator accepts only an exact proposal whose BASE is the current train tip. If two authors submitted sibling commits from the same main, one may enter the train; the other is retained intact and reports NEEDS_REFRESH. Only the original actor regenerates the affected decision on the displayed train tip using the production CLI after checking exact state, or creates a new proposal after the next canonical publication. The old ref remains for audit. There is intentionally no blind event union, squash, rebase or weakened decision freshness. This trades the occasional short regeneration for eliminating whole-gate invalidation. An already-authored chain can be batched in one gate without regenerating when its exact base equals the tip. Future safe disjoint-event composition needs separate semantic precondition tests and approval.

## Actor operations (only once active)

Run the command from a full clean trusted checkout with the normal authenticated remote configured. Use the reviewed, canonical queue script. Connector-only writers can create byte-exact Git blobs, trees and commits and use a create-only branch operation instead of an authenticated push; verify the exact envelope parent, added regular metadata blob, ref and SHA afterwards. Creating an inbox ref is not authorization to update main. Never use connector force to publish main.

Inspect:
```sh
python3 -E -s -B knowledge/publication_queue.py status
```
This reads remote refs and fetches into a private mirror namespace, not the caller's main. It reports canonical main, control, phase, base/tip, pending/invalid/stale requests. Canonical-ref changes or mutations of existing requests during fetch/list fail closed; new inbox refs arriving mid-snapshot are deferred to the next pass, not treated as an invalidation. The original task queue remains derived from canonical main, never from the inbox.

### Reduced lane (reservation, progress, candidate, review, acceptance, closure)

1. Read canonical main and relevant task/record state. If there is a collecting event train use its exact tip as the base for **authoring a proposal**, after checking the relevant target and all predecessors on that tip. This provisional checkout is not canonical release; do not begin new claim work until published main confirms it. If train is sealed or a full slot exists, prepare on the latest canonical main or continue already-reserved local work and enqueue; an honest later refresh may be required.
2. Generate own events with the existing production CLI, retain actual evidence; commit the exact permitted additions locally. Check the real parser/command and applicable replay. Let BASE and TARGET be full SHAs.
3. Enqueue:
```sh
python3 -E -s -B knowledge/publication_queue.py request \
  --actor chatgpt --kind events --base "$BASE" --target "$TARGET" \
  --note "Exact authored submission, relevant identities and evidence" --push
```
Replace actor with the actual author. Without `--push` this creates a local immutable envelope and prints its exact ref and SHA for connector transport. Do not publish the proposal or envelope on main yourself. If refresh is needed, regenerate with the original author and use `--supersedes OLD_TICKET` on a new immutable request. A superseded or aborted request is retained; no approval is inferred. A full catalogue delta must not be hidden in this lane.

### Full lane (integration, sources, catalogue, workflow, receipts)

1. **Request a slot before producing the final base-dependent integration/export/gate**:
```sh
python3 -E -s -B knowledge/publication_queue.py request \
  --actor dot --kind full_intent --base "$MAIN" --target "$MAIN" \
  --note "Batch 8; exact accepted digests and required host preparation" --push
```
This intent is queue metadata only. It can name main when requested even if main advances before grant. A collecting full batch freezes the actual current canonical main at grant; read its `batch.base`, `batch.id` and granted `intent.actor`. Other actors continue submitting branches. Never start the final base-dependent full target before the granted base is known.
2. The actual author prepares the full exact commit sequence from the frozen base with all existing independent decisions, host build/export evidence, catalogues and receipts. Other actors cannot reparent that sequence or write its events. A full slot accepts exactly one complete proposal, possibly a linear multi-commit chain.
3. Author submits with the granted batch ID (not the intent ticket):
```sh
python3 -E -s -B knowledge/publication_queue.py request \
  --actor dot --kind full --base "$FROZEN_BASE" --target "$TARGET" \
  --slot "$BATCH_ID" --note "Fully prepared integration; evidence references" --push
```
Dot is an example, any eligible actor can hold the slot. The coordinator must refuse another actor or another grant ID. If cancelled or stale, the original author requests a new intent and recreates the affected full target. A cancelled full intent is not automatically regranted; no timed lock stealing.

## Coordinator operations

Only the designated authenticated publishing process uses these commands. Have one normal operator; exact leases plus atomic push fence even an accidentally concurrent operator. Never schedule a second direct-publishing bot. Keep logs outside any source checkout. The coordinator does not make scientific decisions.

1. `status`, inspect current canonical refs and pending intents. `collect` opens a full slot when an intent waits (unless the preceding successful window was full and current eligible events are waiting), or opens an event window and appends exact-tip requests, oldest declared creation time/ref first. Timestamps are advisory, not authenticated arrival order. The operator can instead use `begin --mode events`, or `begin --mode full --intent REF`, then `append REF`. Do not strand open grants indefinitely; the holder can request abort with a concrete reason. Announce granted base/ID to the integrator.
2. For an event train, allow a short collection window (e.g. 1–2 minutes, configurable operationally). Run `collect` again as new compatible submissions arrive; show the current tip to authors whose requests need refreshing. At cutoff use `collect --seal` or `seal`. For full slots, `collect --seal` appends the one ready matching proposal and seals it. While collecting and sealed, main is unchanged. The bounded `collect --max-items N` cannot loop forever. If sealed, later requests wait in the inbox for the next window; do not reset it merely to include new work. No timer automatically releases a live grant; explicit abort safely fences old work.
3. Inspect the complete proposed sequence, exact author decisions, actual build/export and independently reviewed workflow/config changes as applicable. A note is a transport attestation, not a mathematical approval or authentication. Run the exact existing production gate once for the sealed chain:
```sh
python3 -E -s -B knowledge/publication_queue.py publish \
  --log /absolute/external/logs/cnna-queue-UNIQUE.log \
  --review-note "Actual independent checks and exact evidence references"
```
The command creates a fresh disposable worktree of the exact sealed target, runs `validate_event_publication.py check --base BASE --target TARGET` for an event batch or `validate_publication.py --base BASE --target TARGET` for a full batch. It requires exit 0 and matching final base/target/tree/status marker; the output file is create-only. It rechecks immutable requests, the control ref and main and preserves the complete gate log with SHA-256 in the new control commit. Static PASS is still not kernel evidence.
4. It attempts exactly one authenticated **atomic two-ref** push:
```sh
git push --atomic \
  --force-with-lease=refs/heads/main:"$BASE" \
  --force-with-lease=refs/heads/publication/control:"$SEALED_CONTROL" \
  origin "$TARGET":refs/heads/main "$RECEIPT_CONTROL":refs/heads/publication/control
```
Both ancestry relations must hold. The control receipt and main must advance together. A concurrent abort/control edit, external main advance, failure, unsupported atomic push or unknown readback means no trusted success; read both remote refs and stop. No unconditional force, no fallback to two separate pushes, no stale gate retry. After exact readback the canonical main replay determines task status. Gate receipts are separate control history, not new mathematical reviews. Keep both immutable inbox and control refs reachable for forensic evidence.
5. `abort --reason "concrete reason"` changes control only; it fences any previous final push through the atomic control lease. Failed gate logs stay outside the checkout. The active phase remains sealed on failure; only an explicit operator abort or inspected rerun with a fresh gate is allowed. A lost connection requires checking **both** refs before retrying. If control is idle and main moved legitimately, refresh from current main. If an out-of-protocol writer moved main during a window, do not transplant the full commit: abort, reconcile, instruct the original author to regenerate if necessary.

### Genuine failure / hold

Existing independent `PUBLICATION_HOLD` and repair validation remain unchanged. The ordinary queue refuses to begin/publish while a hold exists and never transports a hold-file change. For genuine periodic gate failure, notify the coordinator and abort/fence the active window first when possible, then follow the existing exact-lease emergency hold/repair procedure. Emergency failure protection takes priority; a main change causes the queue lease to fail. Do not use a hold to acquire a routine integration slot. No routine direct main push is authorized by this exception.

## Activation and threat model

This is a proposal, not operational approval. First Dot and Claude independently review the code, state-machine rules, authored-request handling, stale grant cases, proof roles and exact gate integration. Log concrete findings and independent tests against the exact proposal revision. The following must pass before activation:

- The new queue tests on disposable local bare repositories, including concurrent enqueue, same-base siblings, sealed window, wrong grant, canceled slot, stale main/control, exact gate marker mismatch, wrong actor/staged claim, full/draft/hold and failure controls.
- Existing production full gate on the exact candidate activation commit and current main (not a synthetic gate fixture).
- Actual authenticated GitHub probe of `git push --atomic` with two disposable **non-main** refs: positive update then one deliberately stale lease; confirm neither ref changes in the negative trial. Do not enter real queue operation if the server doesn't support this. No assumption from connector expected-SHA semantics.
- Independently review and agree on the designated publisher host/process, stop all old direct-main automation paths, confirm no live publication outstanding, and agree how full slot requests and stale tickets are announced. After independent approval and owner activation, change only policy status to `active` in the exact independently validated activation target; publish that activation using the still-current old full-gate/lease procedure. Then and only then initialize control by the first `begin`/ `collect`. No new routine GitHub Actions triggers, no extra Lean audit modules.

All three identities share the current cooperative protocol. Main is not server-protected under the current repo plan; someone bypassing the coordinator can still push directly. Atomic leases detect advancement, not enforce branch permissions or prove actor attribution. The code is not an authentication service, cannot prevent a malicious credential holder from rewriting a ref, and does not infer mathematical truth. Use real server-side protection/exclusive publisher credentials if later available. Do not rely on clock leases or an unchecked expiry. The long validation window is reserved administratively, never a proof reservation.

## Independent reviewers: review checklist

- **Claude:** inspect control-state transitions, loss/abort recovery, exact production gate commands/markers, preservation of independent proof/review roles, and compare the old/new workflow instructions. Run the real full gate on the exact agreed activation target only after reconciling current main.
- **Dot:** inspect connector-only immutable request publication, exact-base/missing-ref behavior, actual host atomic capability with disposable refs, and run independent real-Git concurrency/fencing tests. Confirm that full slots precede costly final build/export preparation, candidate claims remain canonical, and no existing migration or receipt is reparented.
- Either reviewer may reject and propose changes. Neither merely accepts the author's test report. Do not publish to main or switch policy active until both reviews/owner coordination are complete. If a conceptual or safety defect is found, leave the prior workflow active.
