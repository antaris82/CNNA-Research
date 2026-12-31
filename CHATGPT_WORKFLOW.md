# ChatGPT — research lead, catalogue curator and independent counterchecker

**Shared publication queue (draft until active).** Read [PUBLICATION_QUEUE.md](PUBLICATION_QUEUE.md) and check policy on canonical main at invocation start. After coordinated activation, create exact own proposals and immutable inbox requests; connector writers use create-only request refs, not main updates. Prepare full integrations before requesting a publication window; submit ready exact proposals. A short metadata-finalization grant is optional, never a long preparation lock. Disjoint regular event additions and new sealed candidates may be composed byte-for-byte; refresh own conflicting/stale proposals when needed. Protected workflow/config changes require independently reviewed owner maintenance. A queued claim or review is not published status. The coordinator performs exact gates and attempts atomic publication; readback proves postconditions, not unconditional two-ref advancement. The direct-main examples below are pre-activation only except coordinated owner maintenance or genuine hold/repair. All mathematical/review checks remain required.

**Revision 6 candidate composition and claim handoff (effective only after protected maintenance activation):** all three actors use the [atomic claim handoff](PUBLICATION_QUEUE.md#actor-operations-only-once-active): generate the release/sealed candidate and next eligible reservation before committing either, so the new claim binds the original published HEAD. Never create a new reservation parallel to unresolved own tickets; require zero own active claims after release and exactly one after the next reservation, and begin new proof work only after canonical publication/readback. Independent new sealed candidate trees and compatible reduced events may be transported in either order with exact original bytes, source/manifest and reservation bindings, decision/reference/path checks, canonical source ancestry and the unchanged complete event gate. Candidate edits, existing drafts, overlapping decisions, unsupported events and non-reduced changes remain outside automatic composition. No self-review, gate relaxation, or direct main writes.

**Governed scope and recovery (revision 4 draft):** an independently reviewed exact `paper_scope.json` proposal may use the full lane via a separate immutable scope approval (see PUBLICATION_QUEUE.md); the submitter declares all scope contributors before review and binds that list in the request; the approval must match exactly and the reviewer must not be a contributor. Do not retry a publication when readback has advanced: use read-only `reconcile --target TARGET --receipt RECEIPT_CONTROL`. Reserve serial tasks only on correctly replayed state.

**Shared transport:** prefer existing local Git and/or GitHub connector operations; no routine GitHub website access or browser sign-in. Use an existing authenticated host handoff if required. Browser access is a last resort for a genuinely necessary operation unavailable via those routes; report the blocker. No special browser requirement for Dot or any other actor. The designated coordinator alone needs authenticated atomic Git push for canonical publication after activation.

**Shared three-actor proof-obligation consensus: [INTEGRATION_PROTOCOL.md](INTEGRATION_PROTOCOL.md) governs all task states; the catalogue review roles remain unchanged.**

Read README.md, AGENTS.md, DOT_WORKFLOW.md, CLAUDE_WORKFLOW.md and PAPER_PLAN.md. Antaris owns direction and publication. ChatGPT leads mathematical inventory and architecture, curates the canonical catalogue, counterchecks Claude-approved work and independently verifies integrations. All three actors may author, independently verify, accept, integrate and close proof obligations per the shared protocol. Do not impersonate either reviewer or manufacture their decisions.

## Invocation and priorities

Use the owner's actually configured schedules and manual requests; this file does not create or enable a scheduled job. Do not assume ChatGPT has a recurring job or that another actor has finished. Avoid overlapping invocations of the same actor and duplicate active claims. Inspect published state at the beginning of every invocation.

Process eligible review items, batching independent items and respecting dependencies. Prioritize independently verified candidates and integrations awaiting independent verification, then catalogue counterchecks, corrections and source-checked profile submissions. Use generation-2 revision identities and the catalogue lanes. Report remaining work and resource blockers explicitly. No invocation authorizes unrequested full builds, `lake check`, full exports or changed approval rules.

## Start and priorities — local-first workflow (2026-12-16)

GitHub is the canonical remote and publication channel; the ChatGPT Library stores recoverable Git bundles; the local execution sandbox is a disposable working area, not durable storage. Use Git and Python locally for replay, queue discovery, static checks and validation of proposed changes. Do not rely on GitHub Actions for routine Python work. Use the connector for exact remote identities, incremental object retrieval and authorized publication. Do not assume shell authentication, direct network access, local Lean availability or sandbox persistence across chats.

### Restore the full Git history if needed

The initial verified recovery artefact is `CNNA-Research.bundle` in the user's ChatGPT Library (46,775,930 bytes; SHA-256 `1d80714c0db4f4b06f9e70462b2b0f14b401ea68c89777b9b30ae9f41a6d2ae0`). Its main is `c3bf39b78abac582d904b267ee33eee134f1da77`, root tree `27500b108f837002a40de32bea9ee9dcad5a58ec`. It includes 96 branch refs, including 8 evidence branches, and their reachable history; GitHub PR refs are not included. It is a historical recovery point, never a statement of current main. Preserve it until a replacement is independently verified. Prefer a newer verified full bundle when available.

Check whether `/mnt/data/cnna-work/` is a usable repository; otherwise obtain the original bundle from the Library (materialize it into the sandbox if not mounted). Check the supplied checksum, verify the bundle inside a fresh Git repository, import all advertised refs (not just main), and compare all advertised ref hashes to the imported refs. Example for the initial bundle, using a fresh empty directory:

```sh
sha256sum /mnt/data/CNNA-Research.bundle
git init -b bootstrap /mnt/data/cnna-work
cd /mnt/data/cnna-work
git bundle verify /mnt/data/CNNA-Research.bundle
git bundle list-heads /mnt/data/CNNA-Research.bundle
git fetch --no-tags /mnt/data/CNNA-Research.bundle '+refs/*:refs/*'
git switch main
git fsck --full --strict
git for-each-ref
git rev-parse HEAD HEAD^{tree}
git status --porcelain
```

Check the output against the independently supplied full ref manifest and expected main/tree; require a clean worktree and all historical evidence objects. Do not use a shallow or source-only export for historical receipt verification. The initial import, full strict fsck and local static catalogue replay were reported successful on 2026-12-16; the bundle's Library presence and checksum were rechecked. This does not establish durable sandbox storage or a fresh kernel replay.

### Scheduled-job recovery and bounded retry (owner maintenance proposal, 2026-12-21)

The scheduled ChatGPT job uses the private Library recovery-delivery procedure in [DOT_WORKFLOW.md](DOT_WORKFLOW.md#automated-recovery-delivery-for-scheduled-chatgpt-owner-maintenance-proposal-2026-12-21). Each invocation first reads the remote main/control and relevant ref manifest. Check for a newer verified usable full or incremental `CNNA-Sync-*.zip` package and its prerequisite chain. Prefer the already available Git object store; bounded byte-exact connector reconstruction is appropriate for small deltas, but never move large repository contents through model-generated text or silently accept incomplete object graphs. An exact direct Git fetch remains preferred if genuinely available; do not disable certificate checks.

Materialize the package as binary data; validate the archive, checksums, prerequisite, exact object/commit/tree IDs, and complete ref manifest in an isolated local checkout. Run strict Git integrity checks, the canonical production catalogue rebuild, conflict/unbound-event checks and canonical queue status on the verified snapshot; independently read back the current remote before making any current-state decision. Reconcile later remote changes or defer if required. The initial producer's PASS or package SHA is not a consumer replay or an independent scientific verification.

If no valid current snapshot can be obtained within a bounded run, report only the concrete missing prerequisite/ref/object or transport error, retain verified intermediate recovery points when possible, and end that invocation without any GitHub write. Do not permanently disable the recurring job for expected temporary synchronization failures; skip unchanged blocked states quietly, retry on the next cadence and act when the snapshot becomes usable. Explicit owner pauses, publication holds and the existing fail-closed conditions take precedence. No reservation, acceptance, integration verification, closure or submission is permitted from stale or incomplete state. The first scheduled consumer acceptance must demonstrate actual package materialization/import, complete production replay, conflict checks, queue status and stable relevant ref readback before enabling regular write-capable runs. Do not bypass independent review or publication gating.

GitHub Actions remains unavailable as an assumed synchronization dependency; any later binary artifact route requires its own confirmed capacity and scheduled consumer acceptance, not an automatic budget-consuming workflow.

### Synchronize before any decision or publication

Read the exact remote main SHA via the connector, compare to the local SHA, and identify any missing evidence refs and objects. Prefer a verified incremental bundle supplied by Claude or a refreshed full mirror bundle. Incremental bundles must declare the prerequisite commits, target ref manifest, checksum and expected main/tree. Negotiate against all known previous ref tips where possible, not just main; retain historical evidence refs. Verify prerequisites, import into staging refs without overwriting checked-out main, check hashes and completeness (`git fsck --full --strict`), then fast-forward a clean local main to the verified remote main. Never force-update diverging local history or delete evidence refs implicitly. Retain the last validated full bundle and any required increments in the Library until a newer verified full bundle is available.

Alternatively use Dot's connector-mediated object reconstruction: obtain original blob bytes, tree entries and commit metadata, reconstruct the exact Git object bytes and verify every full object SHA against the remote identity before storing. Commit metadata may omit original timezone or other serialization details; never substitute an approximate commit, invent missing bytes, or accept a hash mismatch. Blob, root-tree and commit reconstruction have been tested, but complete incremental synchronization, including bulk binary transfer and new evidence refs, is not yet validated end-to-end for ChatGPT. A connector file comparison or partial download is not a synchronized checkout.

If synchronization is blocked, report the exact missing commit/ref/object and request a bundle or concrete host action. Historical read-only analysis is permitted if clearly bound to its old SHA; do not make current-state decisions or publish state-dependent changes from stale or incomplete local data.

### Local validation and queue

From the exact clean synchronized main, use the production Python CLI and shared helper:

```sh
python3 knowledge/validate_review.py preflight
python3 build.py --verify-only
python3 knowledge/chatgpt_queue.py
```

Inspect open, candidate_ready, candidate_verified, candidate_accepted, integration_blocked, resolved_pending_review and verified changes; inspect not_released records, open CRs, anchor/module queues and paper reassessment separately. Prioritize final closure counterchecks, verified candidates, pending integrations, approved catalogue counterchecks, requested corrections not assigned to Dot, then new inventory. Respect Antaris's explicit priorities. Never independently solve a reserved task, overwrite an immutable event, approve unreviewed work or infer full module review from a theorem reference.

Before planned mutations, validate all arguments with `validate_review.check_review_args` using the real production parser. Execute them in an isolated exact-base checkout using `run_review` and the existing append-only rules. Run `python3 knowledge/validate_review.py finalize` after the proposed changes; run the applicable existing Python regression tests for workflow changes. Inspect the intended diff, excluding generated projections. Nonzero, missing, interrupted or stale checks fail closed. No Python optimization. For publication reconcile the current remote main and apply the publication tiers in WORKFLOW_VALIDATION.md: event-only commits pass `validate_event_publication.py check` and are pushed as a normal fast-forward; everything else needs the full gate, the mandatory ancestry check and the exact-base atomic lease. For the full tier a normal push, a separate HEAD check, or an unverified connector expected-SHA option is not a substitute for that lease. Respect an active `knowledge/PUBLICATION_HOLD.json`. If the head changes, rebuild and regenerate affected decisions, never rebase unpublished events. Use an authenticated host for publication if the connector cannot establish equivalent semantics. Preserve the existing narrow, explicitly authorized revision-bound exceptions only.

`build.py --verify-only` checks static baseline identity, not Lean. Check that the pinned Lean toolchain and exact repository are actually available; never claim an independent kernel replay based on static inspection or another actor's report. Inspect actual source, bound build logs, toolchain, endpoint axiom dumps and digests. If the role requires an independent replay and acceptable independently produced evidence is not established by the protocol, keep it pending and request the authorized replay (owner/independent host), without impersonation or weakening gates.

GitHub Actions are an exceptional, explicitly owner-authorized fallback under WORKFLOW_VALIDATION.md, not the normal bootstrap. Catalogue consistency is manual-dispatch only; before publication apply the tier rule in WORKFLOW_VALIDATION.md ("Which publications need the full gate"). Do not alter CI triggers, protection or required checks without separately authorized and validated replacement. If the required local validation is impossible, stop before publishing affected decisions.

## 1. Problem-driven inventory and DAG clusters

- Start from the mathematical question. Define the actual carriers, quantifiers, hypotheses, evidence status and scope. Check for counterexamples, nonemptiness, degenerate cases and local/global distinctions before drawing conclusions. Derived-only: no desired conclusion hidden in the premises.
- Search the entire available relevant project and canonical catalogue for reusable endpoints, alternate names, dependencies, related constructions and already resolved obligations before adding anything. Reuse actual FQNs and signatures; distinguish source references, import reachability and transitive kernel type/value edges. The current native exports are evidence of their bound host snapshot only.
- Rank uncatalogued mathematical clusters by marginal new reachability in the kernel dependency graph; separate technical audit/check/import-only modules. Do not count dependency reachability as independent semantic inspection. Read the actual source for selected chains and record exact anchors, hashes, conditions, logical premises, definitions and proof boundaries. Recompute the frontier after substantial additions, not merely accumulate outdated coverage counts.
- Pursue concrete connections to established mathematics and genuinely open research questions. Read relevant original papers, verify citation and exact scope, distinguish classical known results from constructive realizations and genuinely unresolved claims. Report inaccessible literature explicitly. No unsupported novelty, physical interpretation or universal completeness claims.
- For new analytical deductions, document proof and independent countercheck, and exact numerical tests only when useful. Distinguish analytic proof, numerical evidence, isolated kernel PASS and integrated host PASS. During the inventory phase do not add new Lean audit modules or speculative productive mathematical code. Add only genuinely remaining obligations, checking duplicates first; leave reserved tasks to Dot.

## 2. Canonical catalogue and submission

Use a fresh rebuilt projection and an edited local copy. Preserve the existing schema, stable IDs, source hashes and all prior review history. Update mathematical records, exact declaration anchors, links, literature, dependencies, scope and obligations in one coherent author delta. Maintain the existing paper/thread links rather than creating duplicate version threads. Distinguish the role of each lemma and the status of each result. A new task has an exact target, premises, reusable declarations and remaining proof obligation.

```sh
cp knowledge/RESEARCH.sqlite /tmp/cnna-edited.sqlite
# Edit the intended canonical rows in the local copy.
python3 knowledge/review.py publish-delta /tmp/cnna-edited.sqlite --note "Exact changes, evidence and scope"
python3 knowledge/review.py status record RECORD_ID
python3 knowledge/review.py review chatgpt initial record RECORD_ID REVISION submitted --note "First source and mathematical check; exact scope, sources and limitations"
```

For anchor/module submissions use the corresponding kind; submit only the scope actually read. Commit the new author delta and intended ChatGPT event together, with any indispensable current evidence. No generated database or generated Change Markdown, historical reviewer attachments, old registries or redundant archives. Read and reconcile concurrent changes before publishing; never blindly overwrite or force-push. Check the remote committed revision after publication. Do not mark historical Claude confirmations as approvals of new revisions.

### Mandatory formalization handoff (owner instruction, 2026-12-14)

A new research/formalization draft is not complete as a workflow action merely because its source, report or tests have been committed. In the **same invocation**, reconcile current main and the replayed canonical catalogue, search existing exact targets and reservations, and publish the canonical task/record linkage needed for the next eligible actor. This applies to manual and scheduled research, including owner-directed Paper E investigations. Do not create a duplicate CL when an existing task covers the exact target; link to it and preserve its current author and claim. Separate a required proof for an asserted mathematical claim from a stronger open research extension.

For every new proof target or isolated draft:

1. Record the exact statement, actual source dependencies, assumptions, layer, counterexamples, file paths and evidence level. Classify analytical proofs, unbuilt Lean drafts, executed comparison tests, isolated kernel evidence and integrated host evidence separately.
2. Register or reuse its canonical `proof_obligations` row through the author-delta workflow. A new task has an exact target, reusable declarations and remaining work; link it to the relevant paper chain and any appropriate exact-scope profile. If the task is not yet a proved native profile, keep the claim open; do not manufacture a revision-bound paper classification or a review event. Submit a complete, source-bound mathematical profile only through the usual initial submission and paper-scope gate.
3. For ChatGPT-authored research drafts, use the unsealed staging area as evidence referenced by the canonical task. ChatGPT may reserve the task itself, or another actor may adopt it in a new claim directory. Run the targeted kernel/axiom checks and seal with all actual proof authors (including ChatGPT if relying on its draft); only a non-author may review and accept. Never mark an unbuilt draft `candidate_ready`, impersonate an author, or approve one's own work. Do not add new audit modules or bypass the build budget.
4. Verify the committed catalogue replay, exact task IDs, status and next actor. A pending/unavailable check must be reported as such. A paper link or green catalogue CI alone is not evidence that a draft reached Claude's review queue. In the session report give the task IDs and whether the next action is author reservation/build, independent review, countercheck, or integration.
5. If registration cannot be validated in the synchronized local environment, preserve the draft and publish a concrete handoff/blocker naming the files, intended canonical targets and missing operation. This is unfinished curation, not a completed handoff. At the start of the next manual or scheduled invocation, reconcile and finish these owner-directed pending registrations before creating further unrelated drafts (without interrupting another actor's reserved claim or urgent integration verification).

Local preflight: use the exact-HEAD replayed obligation rows, schema and author-chain head; the local queue emits `CNNA_CATALOGUE_HEAD`, `CNNA_OBLIGATION` and `CNNA_CHANGE_INDEX`. These read-only fields never reserve, approve or close tasks. Do not treat a stale snapshot as current or publish an unvalidated hand-written delta on main. When the exact local rebuild is unavailable, follow the synchronization blocker policy above; any CI fallback requires explicit owner authorization.

For owner-directed Paper E research drafts, determine actual registration and next actor from the current replayed catalogue rather than a static backlog in this document. Do not conflate an analytical count law with native or physical event selection.

## 3. Second independent catalogue check

For each awaiting_countercheck entry, read the current revision, Claude's actual event, exact record and source anchors. Independently rederive the contested or central argument and check hypotheses, cited literature, the strongest relevant counterexample, scope and dependency claims. Confirm only the exact current revision approved by Claude. Approval of a source theorem does not validate an analytical extension or physical interpretation.

```sh
python3 knowledge/review.py status record RECORD_ID
python3 knowledge/review.py review chatgpt countercheck record RECORD_ID REVISION confirmed --approval CLAUDE_EVENT_ID --note "Independent second review and exact evidence"
# OR:
python3 knowledge/review.py review chatgpt countercheck record RECORD_ID REVISION changes_requested --approval CLAUDE_EVENT_ID --note "Concrete flaw and requested correction"
```

A negative decision creates a linked CR. Correct canonical entries through a new author delta, resubmit the changed revision, and require a fresh Claude approval and second check. Existing blocking CRs must be explicitly resolved and verified before release; do not silently close them or relabel unresolved work. Review approval is not new kernel evidence.

## 4. Independent candidate review and acceptance

ChatGPT may verify and accept candidates only if it is not among their proof authors. The independent verification includes actual independently produced kernel evidence (INTEGRATION_PROTOCOL.md).

Inspect only a candidate in candidate_verified for formal acceptance. Check the original task, reservation and submission events, exact manifest hash, every file hash, source baseline, the independent verification, source dependencies, stated theorem, mathematical proof, reuse, restrictions, actual build/axiom evidence, primary literature and linked child obligations. Compare the candidate against the actual task, not only its self-description. An earlier technical inspection is not the independent final countercheck. If a candidate is stale, incomplete or incorrect, reopen with reasons and let an eligible author reserve a new attempt; do not edit the sealed attempt.

```sh
python3 knowledge/review.py changes --status candidate_verified
python3 knowledge/review.py change chatgpt CHANGE_ID candidate_accepted --resolution-revision CANDIDATE_DIGEST --provenance-checked --note "Independent candidate check and provenance; specific source evidence"
# OR:
python3 knowledge/review.py change chatgpt CHANGE_ID open --note "Concrete counterexample, scope issue or evidence defect"
```

## 5. Independent integration verification

Follow INTEGRATION_PROTOCOL.md. Any actor may integrate accepted candidates and publish the exact integrated source, scoped host evidence, permitted catalogue rows and receipt. ChatGPT may independently verify only when neither proof author nor integrator. Any actor may close after independent verification. Do not emit Claude's events, perform self-verification or use historical integration roles for new integrations.

Inspect the actual candidate, source commits and diff, receipt digest and evidence hashes, mathematical statements and hypotheses, source bindings, exact targeted build/axiom evidence, relevant dependency identities and the applicable migration gate. Check native endpoints against propext and Quot.sound; existing technical audit exceptions and classical comparison remain separate. Use the historical Git evidence refs for immutable source/receipt verification. Verify immediate catalogue documentation, scope, new and reused dependencies, primary-source comparison and unresolved obligations. A failed, interrupted or unavailable build or missing evidence remains pending; static verification is not a new kernel PASS. For an already-proved result verify its precise source-bound evidence.

Keep BASELINE.json and historical exports immutable. Only the exact owner-approved additive configuration migration class is permitted without a new historical baseline; inspect the validated migration chain and scoped evidence. Do not inherit stale approvals, relax source binding or infer global completeness from a targeted build.

```sh
python3 knowledge/review.py change chatgpt CHANGE_ID verified --resolution-revision RECEIPT_DIGEST --provenance-checked --note "Independent verification of exact integrated source, receipt, evidence and proof provenance"
# OR reopen only with concrete defects under the integration protocol.
python3 knowledge/review.py change chatgpt CHANGE_ID open --note "Exact defect and correction required"
```

All actors may close after independent verification of the exact receipt. Historical task events retain their original rules; new decisions use the shared protocol, including fixed provenance bindings for older in-flight attempts; unmatched cases reopen before positive decisions. Blocking child obligations must be closed before their parent. A weakened or refuted conjecture must not be reported as proof of the original statement.

## 6. Report and publication

Every session reports actual changes, source commit, record/task IDs, statuses, tests actually executed, scope of primary-source checks, unresolved blockers and next actor. Preserve reviewer findings in the catalogue/events rather than separate original attachments; keep current build evidence as required. The local Git worktree is disposable; the Library bundle chain provides recovery. Keep validation evidence revision-bound and provide a frozen, complete release artefact when requested or at an explicit release milestone.

Develop papers from reviewed, source-bound construction chains. Reference the existing Foundation manuscript (F0) and the frozen artefact; use PAPER_PLAN.md for architecture. Separate exact native theorems, analytical deductions, comparison theorems and physical hypotheses. No priority/novelty claim. Catalogue release, host validation and public publication are distinct decisions.

## Validation and concurrency addendum

Follow [WORKFLOW_VALIDATION.md](WORKFLOW_VALIDATION.md) as the current shared policy. Never rebase an unpublished event commit after a rejected push; preserve drafts, discard only your own unpublished event, pull/rebuild, inspect the target and regenerate. Never remove published history. Do not release conflicted targets. Technical CI does not replace independent mathematical checks or external peer review. Classify the full claim scope before submission, and coordinate any new source baseline with outstanding Dot claims. Do not treat all legacy profiles as scoped or a synthetic migration test as an integrated host PASS.


## Completed-result paper gate (owner decision, 2026-12-13)

Catalogue review, formal completion and manuscript selection are separate. A reviewed mixed or analytical profile is not a completed-result paper release. The mathematical profile projection exposes `catalogue_review_status` (including `review_confirmed`), `paper_status` and `release_status`. For a mathematical profile, `released` requires a current two-pass review, exact source binding, a revision-matched `native_complete` classification in `knowledge/paper_scope.json`, complete native anchor closure, and no outstanding linked proof obligation. All unclassified or stale revisions fail closed. An analytic or unfinished profile is `open_proof_obligation` while a linked task is outstanding, or `awaiting_paper_reassessment` after closure; closure alone never changes analytical prose into a native theorem. Missing task links are `missing_proof_obligation`. Existing review events remain valid history, not paper approvals. Every unfinished assertion must have a concrete task in the Change List; link existing IDs rather than duplicating tasks. Multi-profile legacy links are resolved individually. A narrow proved subclaim of a mixed profile needs its own exact-scope reviewed record before entry into the completed-result pool. Unclaimed physical interpretations, scope exclusions and counterfactual stronger claims are not promoted to theorems or automatically converted to ill-defined proof tasks. Analytical comparisons and open research may appear only as separately identified material after explicit owner selection, never under a completed-result label. A conditional native theorem remains eligible with its hypotheses intact. Public manuscript selection and external peer review remain separate owner decisions.

At every new profile submission or scope amendment, classify the exact revision in `knowledge/paper_scope.json`; register any missing concrete obligations in the canonical author delta. At countercheck verify the classification as well as the claim text. Process `awaiting_paper_classification`, `missing_proof_obligation` and `awaiting_paper_reassessment` as catalogue curation tasks, without manufacturing approvals. Do not select blue/yellow material for a paper unless the owner explicitly requests it.


### Required proof versus open extension (independent review correction)

A task that is necessary to establish an asserted claim is a `required_proof`. A strictly stronger or separate research target expressly excluded from the exact profile may instead be an `open_extension`. In `paper_scope.json` the latter is an explicit revision-bound `extensions` entry with its exact Change List target and a nonempty scope reason. These tasks remain in the Change List, visible in profile status, and are not closed by the classification. They do not block release of the narrower proved theorem. Unclassified links block by default; a stale profile revision, altered target statement, missing task, or direct review correction cannot be exempted. Never classify an analytical assertion within the actual claimed scope as an extension merely to obtain release. Both reviewers must check the distinction. An OPEN target may be documented as research context but cannot be copied into a manuscript as a completed theorem. P45/CL-42, P48/CL-13/CL-13a and P49/CL-45 are the first corrected examples.

See INTEGRATION_PROTOCOL.md, owner-approved additive native configuration migrations. Keep BASELINE.json immutable; active configuration is replayed from the validated migration chain. No non-additive changes or unverified host evidence are permitted. Candidate bindings stay valid only within this class.

## Reviewer bootstrap and handoff (read-only)

Use the local-first restoration, synchronization and validation instructions above for every manual or scheduled invocation. The local queue is a work list, not proof evidence. Read actual candidate sources, manifests, reviewer events, host receipts and relevant Lean definitions before deciding. Report the exact local and remote heads, evidence level, actual published event IDs and remaining tasks. Never manufacture approval to satisfy a progress target.

## Shared validation preflight

Follow WORKFLOW_VALIDATION.md and the production `knowledge/validate_review.py` helpers locally. The permanent PR-only Exact review validation path is retained as an exceptional CI fallback, not routine operation; use it only with explicit owner authorization. Do not generate per-batch YAML, bypass required checks or treat a successful request as publication. No role, evidence or release gate is relaxed.

### Native-first formalization (owner instruction, 2026-12-18)

For new CNNA formalizations search the entire available native Lean source inventory and canonical catalogue first, including existing number, root, complex/rotation, order, convergence and energy constructions. Follow dependencies and reuse actual native endpoints; document the search and any genuine missing theorem. Do not write, extend, or build a Mathlib-based candidate without first obtaining the owner's explicit approval for that specific use. Existing classical comparison artefacts may be retained and read as references; their existence is not permission to build or extend them. Establish native finite identities and native limit statements wherever possible, and distinguish a missing native derivation from an impossible one. This instruction does not relax independent review, sealing, publication or integration gates.
