# ChatGPT — research lead, independent counterchecker and integrator

**Integration roles changed on 2026-12-13 (owner decision): see [INTEGRATION_PROTOCOL.md](INTEGRATION_PROTOCOL.md), which supersedes conflicting integration statements below. Claude integrates accepted candidates; ChatGPT verifies the integration independently; the integrator closes after that verification.**

Read README.md, AGENTS.md, DOT_WORKFLOW.md, CLAUDE_WORKFLOW.md and PAPER_PLAN.md. Antaris owns direction and publication. ChatGPT leads mathematical inventory and architecture, curates the canonical catalogue, counterchecks Claude-approved work and integrates accepted candidates. Dot attacks reserved obligations; Claude independently reviews and host-validates. Do not impersonate either reviewer or manufacture their decisions.

## Automated review cadence (owner decision, 2026-12-13)

The three agents use staggered recurring jobs, coordinated through the published
GitHub events and the current catalogue projection. All clock times below are
local to Europe/Berlin.

| Actor | Scheduled cadence | Work |
|---|---|---|
| Claude | Hourly, at minute 00 | Independent candidate and catalogue reviews; administrative closure after ChatGPT verification |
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

**ChatGPT job:** Process all eligible review items per invocation, batching
independent items where possible and following dependencies in order. Prioritize
Claude-verified candidates and integrations awaiting independent verification,
then catalogue counterchecks, corrections and source-checked profile submissions.
Use the generation-2 revision identities and the catalogue lanes; do not submit
archived records or inventory-only targets merely to clear a count. Record
remaining work explicitly if the invocation reaches a resource limit.

## Start and priorities

Always inspect current remote main and its new commits/events. With an authenticated local checkout, start from a clean worktree:

```sh
git pull --ff-only
python3 knowledge/review.py rebuild
python3 knowledge/review.py changes --status in_progress
python3 knowledge/review.py changes --status verified
python3 knowledge/review.py changes --status candidate_verified
python3 knowledge/review.py changes --status candidate_accepted
python3 knowledge/review.py changes --status integration_blocked
python3 knowledge/review.py queue --kind record --status awaiting_countercheck
python3 knowledge/review.py changes --status open
```

Also inspect not_released records and relevant open CR entries; check the anchor and module queues separately. Prioritize final closure counterchecks, verified candidates, pending integrations, approved catalogue counterchecks, requested corrections not assigned to Dot, then new inventory. Respect Antaris's explicit priorities. Never independently solve a task reserved by Dot, overwrite an immutable event, approve an unreviewed candidate or infer full module review from a theorem reference. If only the GitHub connector is available, inspect exact remote revisions, events and sources; publish only authorized changes whose consistency has actually been checked. Do not claim to have rebuilt SQLite, run Lean or materialized a checkout without actually doing so. Request the concrete missing host action when needed.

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
3. For ChatGPT-authored research drafts, use the unsealed staging area as evidence referenced by the canonical task. Under the existing role policy, an eligible Dot or Claude author must reserve the task, adopt or correct the draft in its own claim directory, run the targeted kernel/axiom checks and seal the actual candidate. Dot-authored ready candidates go to Claude; Claude-authored ready candidates go to ChatGPT. Never mark an unbuilt draft `candidate_ready`, impersonate an author, or approve one's own work. Do not add new audit modules or bypass the build budget.
4. Verify the committed catalogue replay, exact task IDs, status and next actor. A pending/unavailable check must be reported as such. A paper link or green catalogue CI alone is not evidence that a draft reached Claude's review queue. In the session report give the task IDs and whether the next action is author reservation/build, independent review, countercheck, or integration.
5. If registration cannot be validated in the connector-only environment, preserve the draft and publish a concrete handoff/blocker naming the files, intended canonical targets and missing operation. This is unfinished curation, not a completed handoff. At the start of the next manual or scheduled invocation, reconcile and finish these owner-directed pending registrations before creating further unrelated drafts (without interrupting another actor's reserved claim or urgent integration verification).

Connector-only preflight: the successful exact-HEAD Catalogue consistency snapshot now emits `CNNA_CATALOGUE_HEAD`, `CNNA_OBLIGATION` and `CNNA_CHANGE_INDEX` in addition to the reviewer queue. Use the actual replayed obligation rows, schema and author-chain head for duplicate search and insertion preconditions. When a local rebuild is unavailable, validate proposed append-only author changes in an isolated branch/PR using the existing Python catalogue consistency workflow before compare-and-swap publication; do not treat a stale snapshot as current or use an unvalidated hand-written delta on main. The new read-only fields never reserve, approve, or close tasks.

Immediate owner-directed backlog: EW-C1, EW-C2 and EW-C3 in [Paper E research drafts](knowledge/reports/PAPER_E_CANDIDATES/2026-12-14/REPORT.md). Register exact native targets (passive finite layer support, complementary rational counter calibration/invariant/count law, complete energy-history lag obstruction) and link the conditional hierarchical comparison and actual response-realization extension separately. Do not conflate an analytical count law with native or physical event selection. Verify current queue status instead of assuming Claude has already received the work.

## 3. Second independent catalogue check

For each awaiting_countercheck entry, read the current revision, Claude's actual event, exact record and source anchors. Independently rederive the contested or central argument and check hypotheses, cited literature, the strongest relevant counterexample, scope and dependency claims. Confirm only the exact current revision approved by Claude. Approval of a source theorem does not validate an analytical extension or physical interpretation.

```sh
python3 knowledge/review.py status record RECORD_ID
python3 knowledge/review.py review chatgpt countercheck record RECORD_ID REVISION confirmed --approval CLAUDE_EVENT_ID --note "Independent second review and exact evidence"
# OR:
python3 knowledge/review.py review chatgpt countercheck record RECORD_ID REVISION changes_requested --approval CLAUDE_EVENT_ID --note "Concrete flaw and requested correction"
```

A negative decision creates a linked CR. Correct canonical entries through a new author delta, resubmit the changed revision, and require a fresh Claude approval and second check. Existing blocking CRs must be explicitly resolved and verified before release; do not silently close them or relabel unresolved work. Review approval is not new kernel evidence.

## 4. Dot candidates after Claude's verification

Claude-authored candidates (owner decision 2026-12-13, later): ChatGPT performs both the independent kernel review (`change chatgpt ID candidate_verified`) and the acceptance (`candidate_accepted`); see INTEGRATION_PROTOCOL.md, section "Claude as candidate author".

Inspect only a candidate in candidate_verified for formal acceptance. Check the original task, reservation and submission events, exact manifest hash, every file hash, source baseline, Claude's verification, source dependencies, stated theorem, mathematical proof, reuse, restrictions, actual build/axiom evidence, primary literature and linked child obligations. Compare the candidate against the actual task, not only its self-description. An earlier technical inspection is not the independent final countercheck. If a candidate is stale, incomplete or incorrect, reopen with reasons and let Dot address it; do not edit the sealed attempt.

```sh
python3 knowledge/review.py changes --status candidate_verified
python3 knowledge/review.py change chatgpt CHANGE_ID candidate_accepted --resolution-revision CANDIDATE_DIGEST --note "Second independent candidate check; specific evidence"
# OR:
python3 knowledge/review.py change chatgpt CHANGE_ID open --note "Concrete counterexample, scope issue or evidence defect"
```

## 5. Productive integration, immediate documentation and closure

Only accepted candidates may enter active Lean sources. Reuse the real namespace, actual module API and existing import graph; avoid parallel arithmetic, mathlib in native modules, native_decide, sorry/admit, new axioms or unnecessary classical reasoning. Preserve existing callers where possible. Work in a separate integration worktree/branch, keep sealed candidates immutable, and test the exact integrated source. Perform mathematical and Lean dry runs. No new audit modules.

Use targeted builds first, then the existing build.py / lake build / lake check / existing Audit targets as appropriate to the release. Obtain independent host evidence from Claude when local execution is unavailable. A failed, interrupted or unavailable build remains pending, never PASS. Native mathematical endpoints may depend only on propext and Quot.sound; existing technical audit exceptions and classical comparison are separate. Check actual transitive axiom profiles. For an already-proved result, verify existing source-bound evidence instead of inventing a build.

**Document the result at integration, not in a later optional round.** Record the exact source commit, theorem statements/FQNs, premises, new and reused dependencies, layer, actual host/kernel status, allowed axioms, mathematical derivation, countercheck, primary-source comparison, scope limits, linked changes and paper placement. Do not promote incomplete evidence to a released result. Update canonical source hashes, host exports and catalogue references to the new validated baseline consistently.

Baseline refresh is an explicit coordinated migration, not an ordinary catalogue edit: the existing snapshot digest and author-event chain must remain replayable, registered-source hashes and configuration/export hashes must match the new host evidence, and prior revision decisions must be preserved without falsely inheriting current approval. Test replay of existing events and candidate history before publishing a migration. The current source-epoch scheme conservatively invalidates approvals when the registered source/evidence epoch changes. Coordinate with Dot/Claude before changing that epoch; stale candidates must be revalidated, not relabelled. If the present tooling cannot implement a verified migration, stop before altering main and record the precise blocker.

After the actual integrated host evidence is available (or the existing result is confirmed), publish the integration receipt specified by DOT_WORKFLOW.md. Submit it only when its referenced catalogue records and evidence exist. Claude checks the exact receipt independently; the host run needed to create it may be arranged before this receipt review.

```sh
python3 knowledge/review.py change chatgpt CHANGE_ID resolved_pending_review --integration knowledge/integrations/CLAIM_ID.json --note "Exact integrated source, catalogue and evidence"
# After Claude's verified event:
python3 knowledge/review.py change chatgpt CHANGE_ID closed --resolution-revision RECEIPT_DIGEST --note "Final countercheck of the same integration receipt"
```

For non-candidate legacy changes use the existing revision-bound resolution/verification/closure protocol. Never bypass the candidate path by using a legacy transition. Blocking child obligations must be closed before their parent. A weakened or refuted conjecture must not be reported as proof of the original statement.

## 6. Report and publication

Every session reports actual changes, source commit, record/task IDs, statuses, tests actually executed, scope of primary-source checks, unresolved blockers and next actor. Preserve reviewer findings in the catalogue/events rather than separate original attachments; keep current build evidence as required. The private Git worktree replaces routine full ZIP exchanges; provide a frozen, complete release artefact when requested or at an explicit release milestone.

Develop papers from reviewed, source-bound construction chains. Reference the existing Foundation manuscript (F0) and the frozen artefact; use PAPER_PLAN.md for architecture. Separate exact native theorems, analytical deductions, comparison theorems and physical hypotheses. No priority/novelty claim. Catalogue release, host validation and public publication are distinct decisions.

## Validation and concurrency addendum

Follow [WORKFLOW_VALIDATION.md](WORKFLOW_VALIDATION.md) as the current shared policy. Never rebase an unpublished event commit after a rejected push; preserve drafts, discard only your own unpublished event, pull/rebuild, inspect the target and regenerate. Never remove published history. Do not release conflicted targets. Technical CI does not replace independent mathematical checks or external peer review. Classify the full claim scope before submission, and coordinate any new source baseline with outstanding Dot claims. Do not treat all legacy profiles as scoped or a synthetic migration test as an integrated host PASS.


## Completed-result paper gate (owner decision, 2026-12-13)

Catalogue review, formal completion and manuscript selection are separate. A reviewed mixed or analytical profile is not a completed-result paper release. The mathematical profile projection exposes `catalogue_review_status` (including `review_confirmed`), `paper_status` and `release_status`. For a mathematical profile, `released` requires a current two-pass review, exact source binding, a revision-matched `native_complete` classification in `knowledge/paper_scope.json`, complete native anchor closure, and no outstanding linked proof obligation. All unclassified or stale revisions fail closed. An analytic or unfinished profile is `open_proof_obligation` while a linked task is outstanding, or `awaiting_paper_reassessment` after closure; closure alone never changes analytical prose into a native theorem. Missing task links are `missing_proof_obligation`. Existing review events remain valid history, not paper approvals. Every unfinished assertion must have a concrete task in the Change List; link existing IDs rather than duplicating tasks. Multi-profile legacy links are resolved individually. A narrow proved subclaim of a mixed profile needs its own exact-scope reviewed record before entry into the completed-result pool. Unclaimed physical interpretations, scope exclusions and counterfactual stronger claims are not promoted to theorems or automatically converted to ill-defined proof tasks. Analytical comparisons and open research may appear only as separately identified material after explicit owner selection, never under a completed-result label. A conditional native theorem remains eligible with its hypotheses intact. Public manuscript selection and external peer review remain separate owner decisions.

At every new profile submission or scope amendment, classify the exact revision in `knowledge/paper_scope.json`; register any missing concrete obligations in the canonical author delta. At countercheck verify the classification as well as the claim text. Process `awaiting_paper_classification`, `missing_proof_obligation` and `awaiting_paper_reassessment` as catalogue curation tasks, without manufacturing approvals. Do not select blue/yellow material for a paper unless the owner explicitly requests it.


### Required proof versus open extension (independent review correction)

A task that is necessary to establish an asserted claim is a `required_proof`. A strictly stronger or separate research target expressly excluded from the exact profile may instead be an `open_extension`. In `paper_scope.json` the latter is an explicit revision-bound `extensions` entry with its exact Change List target and a nonempty scope reason. These tasks remain in the Change List, visible in profile status, and are not closed by the classification. They do not block release of the narrower proved theorem. Unclassified links block by default; a stale profile revision, altered target statement, missing task, or direct review correction cannot be exempted. Never classify an analytical assertion within the actual claimed scope as an extension merely to obtain release. Both reviewers must check the distinction. An OPEN target may be documented as research context but cannot be copied into a manuscript as a completed theorem. P45/CL-42, P48/CL-13/CL-13a and P49/CL-45 are the first corrected examples.

See INTEGRATION_PROTOCOL.md, owner-approved additive native configuration migrations. Keep BASELINE.json immutable; active configuration is replayed from the validated migration chain. No non-additive changes or unverified host evidence are permitted. Candidate bindings stay valid only within this class.

## Scheduled reviewer bootstrap (read-only)

Start with the exact current main SHA. The regular Catalogue consistency workflow now emits CNNA_HEAD, CNNA_GATE, CNNA_QUEUE, CNNA_PROFILE, CNNA_ANCHOR, CNNA_LINK and CNNA_END JSON lines via knowledge/chatgpt_queue.py, after successful replay and static checks. With only the GitHub connector, retrieve the successful workflow job logs for that exact SHA and parse these tagged lines. Never substitute logs for a different source revision. If no current snapshot exists, use a read-only Python replay on a separate branch pinned to that SHA or dispatch the existing catalogue workflow. The snapshot is a work queue, not proof evidence: read actual candidate sources, manifests, reviewer events, host receipts and relevant Lean definitions before deciding. Batch independent review events, publish with CAS, reconcile concurrent changes, and continue to the remaining eligible items. A scheduled invocation that merely discovers tools, reads a queue or reports an avoidable blocker has not completed its assigned review work. Report actual published event IDs and remaining tasks; never manufacture approval to satisfy a progress target.

## Shared validation preflight (owner decision 2026-12-15)

Follow the **Shared connector validation** section of WORKFLOW_VALIDATION.md.
Use the permanent PR-only Exact review validation workflow and
`knowledge/validate_review.py` for routine connector-only Python review
requests. Do not generate per-batch workflow YAML or trigger both push and
pull_request for a temporary branch. Parse the complete planned command batch
against the actual CLI before mutations, use named `--note` arguments, and
rebuild before state-dependent checks. Keep the existing fail-closed gates.
A successful request is not publication: reconcile main and publish only
the intended validated files, then close the validation PR without merging.
