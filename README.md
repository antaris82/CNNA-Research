# CNNA Research — shared working repository

Private working repository for the native CNNA / LocalStar / rootless Omega project. This is a research workspace, not a public release or a claim of novelty.

**Source baseline:** HOST_0206, Lean 4.35.0; slim host replay PASS with the CL-77 exporter fix. Comparison replay (CL-10) remains open. Initial catalogue: Unified Research 12. The collaboration schema is a new working layer, not a new mathematical release. The native host result is inherited from the unchanged Lean sources; the modified snapshot-reading part of the build wrapper has only been checked statically here.

**Integration roles changed on 2026-12-13 (owner decision): see [INTEGRATION_PROTOCOL.md](INTEGRATION_PROTOCOL.md), which supersedes conflicting integration statements below. Claude integrates accepted candidates; ChatGPT verifies the integration independently; the integrator closes after that verification.**

## December research handoff

[Paper H · From spin closure to physical time, CL-204–210](knowledge/reports/PAPER_H/README.md) · [Clocks and semiclassical limits](knowledge/reports/PAPER_H/LIMITS.md) · [Open work across the series](knowledge/reports/PAPER_H/OPEN.md)

[Paper G · CNNA and formulations of quantum field theory](knowledge/reports/PAPER_G/README.md) · [CL-181–189 and draft sources](knowledge/reports/PAPER_G/README.md#6-adoption-and-evidence) · [Joint Lean replay](knowledge/reports/PAPER_G/joint/README.md)

[Paper G follow-up · Dynamics and ground states, CL-190–203](knowledge/reports/PAPER_G/dynamics/README.md) · [Operator algebras and types](knowledge/reports/PAPER_G/dynamics/types/README.md) · [Signed responses](knowledge/reports/PAPER_G/dynamics/cfs/README.md)

[Paper H supplement · Construction order, CL-211–214](knowledge/reports/PAPER_H/order/README.md) · [Refinement clock](knowledge/reports/PAPER_H/order/CLOCK.md) · [First and permanent records](knowledge/reports/PAPER_H/order/EVENT.md)

[Paper H · Regional dynamics on Ω, CL-215–220](knowledge/reports/PAPER_H/local_global/README.md) · [Sampling theorem](knowledge/reports/PAPER_H/local_global/SAMPLING.md) · [Logic of detector histories](knowledge/reports/PAPER_H/local_global/LOGIC.md)

[Paper H · Resonant stars and common clocks, CL-221–226](knowledge/reports/PAPER_H/selection/README.md) · [Stable mean](knowledge/reports/PAPER_H/selection/TICKS.md) · [Outward histories](knowledge/reports/PAPER_H/selection/HISTORY.md)

[Paper H · Recurrent views and time, CL-227–234](knowledge/reports/PAPER_H/reactivation/README.md) · [Switching](knowledge/reports/PAPER_H/reactivation/SWITCH.md) · [Arbitrary powers](knowledge/reports/PAPER_H/reactivation/POWER.md)

[Paper H · Frustration, CL-235–240](knowledge/reports/PAPER_H/frustration/README.md) · [Local choice](knowledge/reports/PAPER_H/frustration/CHOICE.md) · [Growing views](knowledge/reports/PAPER_H/frustration/GLOBAL.md)

[Paper H · Transport and time, CL-241–246](knowledge/reports/PAPER_H/transport/README.md) · [Two rates](knowledge/reports/PAPER_H/transport/JOINT.md) · [Fixed-edge rotation](knowledge/reports/PAPER_H/transport/MIX.md)

[Paper H · Ordered passages, CL-247–252](knowledge/reports/PAPER_H/passages/README.md) · [Global limit](knowledge/reports/PAPER_H/passages/DIAGONAL.md) · [Carried feedback](knowledge/reports/PAPER_H/passages/RELATIVE.md)

[Paper H · Coupled responses, CL-253–259](knowledge/reports/PAPER_H/coupling/README.md) · [Real firings](knowledge/reports/PAPER_H/coupling/FIRING.md) · [Connected limits](knowledge/reports/PAPER_H/coupling/CONNECTED.md)

[Paper H · Three-site dynamics, CL-260–267](knowledge/reports/PAPER_H/triple/README.md) · [Calibration](knowledge/reports/PAPER_H/triple/CALIBRATION.md) · [Positive energy and local reads](knowledge/reports/PAPER_H/triple/LOCALITY.md)

[Paper H · Relative phase and persistent records, proposed CL-268–275](knowledge/reports/PAPER_H/phase_reference/README.md) · [Protected reference](knowledge/reports/PAPER_H/phase_reference/RELATIVE_RECORD.md) · [Late phase and dispersal](knowledge/reports/PAPER_H/phase_reference/SPECTRAL.md)

[Paper H · Active reference and collective clock, proposed CL-276–280](knowledge/reports/PAPER_H/active_reference/README.md) · [Spectral clock](knowledge/reports/PAPER_H/active_reference/SPECTRAL_CLOCK.md) · [Primary literature](knowledge/reports/PAPER_H/active_reference/LITERATURE.md)

[Paper H · Growing regional access and record cost, proposed CL-280–282](knowledge/reports/PAPER_H/regional_access/README.md)

[Paper H · Monotone reference and coupled regeneration, proposed CL-283–287](knowledge/reports/PAPER_H/monotone_reference/README.md)

[Paper H · Conserved-energy degenerate reference, proposed CL-288–291](knowledge/reports/PAPER_H/conserved_reference/README.md)

[Paper H · Ancestral coherent steering, proposed CL-292–295](knowledge/reports/PAPER_H/ancestral_steering/README.md)

[Paper E, Paper F and the bridges](knowledge/reports/EF_WORKFLOW_2026-12-19/README.md) · [Task and source index](knowledge/reports/EF_WORKFLOW_2026-12-19/TASKS.md) · [Construction sites and cross-references](knowledge/reports/PAPER_INTERFACES.md)

**Staging status of CL-268–295:** proposed IDs, no registration or release implied. Use the canonical replay for current assignments and approvals. The index distinguishes archived drafts, submissions for paper review and open research.

## Rules and responsibilities

- Antaris owns the repository and decides research direction, permissions, and publication.
- ChatGPT reads modules, checks the existing catalogue and dependency graph, creates or revises mathematical catalogue entries, integrates Dot's observations, and performs a second, independent countercheck after Claude approves the exact revision. See [CHATGPT_WORKFLOW.md](CHATGPT_WORKFLOW.md) for inventory, author submission, counterchecks and integration verification.
- Claude reviews submitted entries against their sources, hypotheses, dependency paths, evidence and literature. Claude must not rewrite mathematical entries, Lean sources, canonical catalogue patches or author conclusions. A negative decision creates a change request and sets the entry to not released. A qualified review is not an approval. Claude also performs host validation when requested. See [CLAUDE_WORKFLOW.md](CLAUDE_WORKFLOW.md) for the complete review, candidate verification, integration checks and initial live acceptance test.
- Dot independently attacks recorded proof obligations, reserves one task at a time, and delivers isolated, documented candidate modules. Dot may create linked follow-up obligations but may not approve or close its own work. See [DOT_WORKFLOW.md](DOT_WORKFLOW.md). Claude integrates accepted candidates (INTEGRATION_PROTOCOL.md).
- No new Lean audit modules. During collection, Dot may formalize isolated candidates outside registered libraries; Claude integrates only after independent verification and ChatGPT's countercheck and acceptance. Preserve native restrictions, explicit assumptions, source and host evidence, and the separate comparison package.
- Keep original Dot/Claude attachments outside this repository; retain their integrated observations and current build evidence. Do not retain old registries, historical consolidations or duplicate archives here.
- No global classical assumptions, native_decide, sorry or proof escapes in native mathematical sources. The existing technical audit exception is scoped to the prior host evidence. Distinguish source evidence, host evidence, analytical claims and physical interpretation.

## Git and database

The canonical catalogue consists of one compressed initial SQLite snapshot (`knowledge/catalogue.sqlite.gz`) and append-only author deltas under `knowledge/catalogue_events/chatgpt/`. The immutable review and change events live under `knowledge/events/<actor>/`. The uncompressed `knowledge/RESEARCH.sqlite` and generated `knowledge/CNNA_CHANGE_LIST.md` are local projections, not shared writable files. Do not commit them. Do not edit the initial snapshot to perform routine research updates. Never overwrite another actor's event.

Use Python 3.11 or newer and the pinned Lean/Lake toolchain for builds. Start each session with:

```sh
git pull --ff-only
python3 knowledge/review.py rebuild
python3 knowledge/query.py summary
python3 knowledge/review.py queue --kind record --status awaiting_review
python3 knowledge/review.py status record P92
python3 knowledge/review.py queue --kind record --status awaiting_countercheck
python3 knowledge/review.py changes --status open
```

All reviews must name the current target revision returned by `status` and contain a concrete evidence note. The revision covers the record, associated declaration/source anchors, literature links and the source/evidence epoch. Changing that content or the source epoch invalidates prior approvals. Native anchors and explicitly scoped records may use the v2 transitive dependency identity; other targets retain the conservative global epoch. See WORKFLOW_VALIDATION.md for the precise scope and migration limits. Existing historical evidence is retained but is not automatically promoted to a new approval. The 108 existing problem profiles have a recorded legacy first-pass status, not a new Claude approval; other targets must be explicitly submitted. A module reference or partial reading is not a complete module review. Use `knowledge/module_roles.tsv` to separate mathematical modules and technical infrastructure.

```sh
# Substitute the actual current revision and evidence.
python3 knowledge/review.py review chatgpt initial record P92 REVISION submitted --note "Source reading and scope"
python3 knowledge/review.py review claude review record P92 REVISION approved --note "Independent semantic review"
python3 knowledge/review.py review claude review record P92 REVISION changes_requested --note "Concrete flaw and requested correction"
python3 knowledge/review.py review chatgpt countercheck record P92 REVISION confirmed --approval CLAUDE_EVENT_ID --note "Second source and argument check"
```

The two Claude commands are alternatives, not successive mandatory steps. A rejection automatically opens a unique change request. Use `status` again after any amendment. Only an author submission, current Claude approval, current ChatGPT countercheck and absence of blocking open changes for the target can yield released status. Release of a catalogue statement is not proof of mathematical novelty or a new Lean kernel result. Module, declaration and record reviews have distinct scopes. Dot's survey phase accepts observed, partial or changes_requested, never Claude's approval.

ChatGPT prepares catalogue edits in a separate local SQLite copy. Start from the current rebuilt projection, not an earlier copy. The author delta stores exact old/new rows and the preceding catalogue event; the script rejects a stale editor copy or a fork.

```sh
cp knowledge/RESEARCH.sqlite /tmp/cnna-edited.sqlite
# Edit only the intended canonical catalogue rows in /tmp/cnna-edited.sqlite.
python3 knowledge/review.py publish-delta /tmp/cnna-edited.sqlite --note "Explanation of source-bound additions"
# Commit only the new author delta and intended new event files.
git status --short
```

Claude only adds its own review/change events and actual host evidence. Dot adds its own events and isolated candidate code, reports and evidence; it does not edit canonical catalogue rows or registered source modules. Pull before writing; if a Git conflict or event fork appears, stop and reconcile rather than overwriting. Actor strings encode the protocol, not authenticated identities. Use separate GitHub identities/branches and repository access rules if technical enforcement is required; owner permissions and a shared account can bypass these rules. Do not edit, remove or rebase already published event files. Use new events to supersede decisions. A wrong published note is corrected by an append-only erratum of the same actor (`review.py erratum`, see WORKFLOW_VALIDATION.md); the original stays visible. No auto-merge is configured.

Change states: open, partial, in_progress, blocked, candidate_ready, candidate_verified, candidate_accepted, integration_blocked, resolved_pending_review, verified, closed, and needs_triage (legacy entries only). Dot-specific transitions and required integration receipts are defined in DOT_WORKFLOW.md. Claude can reject or reopen. For integrations since 2026-12-13 the integrator (Claude) proposes the resolution, the other reviewer (ChatGPT) verifies the same resolution digest, and the integrator closes only after that verification (INTEGRATION_PROTOCOL.md); older integrations keep their recorded roles. New requests have collision-free CR IDs; existing CL IDs remain unchanged. The full legacy change document is preserved in `workflow_legacy_change_document`; the local Markdown view is generated and must not be edited.

```sh
python3 knowledge/review.py changes
python3 knowledge/review.py open-change claude record P92 REVISION --note "Evidence and requested correction"
python3 knowledge/review.py change chatgpt CR_ID resolved_pending_review --resolution-revision SHA256 --note "Resolution and evidence"
python3 knowledge/review.py change claude CR_ID verified --resolution-revision SHA256 --note "Independent verification"
python3 knowledge/review.py change chatgpt CR_ID closed --resolution-revision SHA256 --note "Closure countercheck"
```

For a linked claim use its corrected revision digest; for a technical task use the SHA-256 of the specific evidence. Partial work remains partial. Do not close a mathematical obligation merely because an analytic countercheck or an axiom probe passes.

## Existing build interface

```sh
./build.py --verify-only
./build.py
./build.py --axioms
./build.py --axioms --comparison
```

The first command checks the archived source and compressed catalogue baseline, not a fresh Lean proof or the semantics of review events. Native and comparison statuses remain distinct. The build evidence is kept in `knowledge/host0206/`. A source or host-export change needs an explicit new baseline, not a relabelling of previous evidence. The inherited exporter is unchanged; CL-77's recursion-depth fix remains in the build wrapper. The historical cold archive is not included here; some unmined documents and historical locators still require the owner-held archive.

## Paper and publication

See [PAPER_PLAN.md](PAPER_PLAN.md). The existing Foundation manuscript is the starting reference, not a chapter to rewrite. Select claims after the two-pass review; the catalogue remains broader than the papers. All new repository documentation is in English. Separate exact native results, analytic consequences and conditional continuum/physical interpretations. No priority or novelty claims. Public DOI snapshots are frozen, reviewed exports; the private working repository is not automatically published.

A hosted SQL service can later replace the local projection, provided that revisions, actor-specific permissions, transactional change history and immutable source/evidence bindings are preserved. Do not place database credentials in Git, issues or review events.

## Dot task queue and immediate release documentation

Run `python3 knowledge/review.py rebuild` then `python3 knowledge/review.py dot-queue`. A published `in_progress` event with `assignee=dot` reserves the task; do not duplicate it. Review `candidate_ready` and `candidate_verified` via `python3 knowledge/review.py changes --status <state>`. Dot's sealed candidates are outside all registered Lean libraries. Follow [DOT_WORKFLOW.md](DOT_WORKFLOW.md) and [candidates/README.md](candidates/README.md). Every newly released build must have its exact mathematical and build evidence documented in the shared catalogue at the time of release. An isolated PASS is not a productive release.

## Claude review entry point

Follow [CLAUDE_WORKFLOW.md](CLAUDE_WORKFLOW.md). Prioritize integration receipts, submitted candidates and then submitted catalogue records. Never change active Dot claims, mathematical entries or sealed candidates. Publish only actual independent decisions and current host evidence. The first live acceptance test uses a real submitted catalogue profile while Dot works on its first task.

## ChatGPT research and integration entry point

Follow [CHATGPT_WORKFLOW.md](CHATGPT_WORKFLOW.md). Prioritize verified work and closure counterchecks, then new inventory. Coordinate source-epoch changes with Dot and Claude; the existing author history and sealed candidate evidence must remain replayable. Obtain actual integrated host evidence and update mathematical documentation together with each release. Do not equate candidate readiness with closure.

## CI, concurrency and external peer review

[WORKFLOW_VALIDATION.md](WORKFLOW_VALIDATION.md) defines the binding and conflict protocol and the single active Dot claim rule (no pending-candidate cap). Read it before every write. Routine checks run locally (`knowledge/validate_publication.py`, tier rule in WORKFLOW_VALIDATION.md); Catalogue consistency is manual-dispatch only. Technical CI, internal review and external peer review are distinct. All current results remain not_peer_reviewed; no Pages publication is configured.


## Completed-result paper gate (owner decision, 2026-12-13)

Catalogue review, formal completion and manuscript selection are separate. A reviewed mixed or analytical profile is not a completed-result paper release. The mathematical profile projection exposes `catalogue_review_status` (including `review_confirmed`), `paper_status` and `release_status`. For a mathematical profile, `released` requires a current two-pass review, exact source binding, a revision-matched `native_complete` classification in `knowledge/paper_scope.json`, complete native anchor closure, and no outstanding linked proof obligation. All unclassified or stale revisions fail closed. An analytic or unfinished profile is `open_proof_obligation` while a linked task is outstanding, or `awaiting_paper_reassessment` after closure; closure alone never changes analytical prose into a native theorem. Missing task links are `missing_proof_obligation`. Existing review events remain valid history, not paper approvals. Every unfinished assertion must have a concrete task in the Change List; link existing IDs rather than duplicating tasks. Multi-profile legacy links are resolved individually. A narrow proved subclaim of a mixed profile needs its own exact-scope reviewed record before entry into the completed-result pool. Unclaimed physical interpretations, scope exclusions and counterfactual stronger claims are not promoted to theorems or automatically converted to ill-defined proof tasks. Analytical comparisons and open research may appear only as separately identified material after explicit owner selection, never under a completed-result label. A conditional native theorem remains eligible with its hypotheses intact. Public manuscript selection and external peer review remain separate owner decisions.

To inspect completed mathematical paper candidates, run `python3 knowledge/review.py queue --kind record --status released`; the `status` and `query.py record` outputs also show the independent catalogue review and paper axes. Use `--status open_proof_obligation`, `--status awaiting_paper_classification`, or `--status awaiting_paper_reassessment` for internally reviewed but not paper-released profiles.

See INTEGRATION_PROTOCOL.md, owner-approved additive native configuration migrations. Keep BASELINE.json immutable; active configuration is replayed from the validated migration chain. No non-additive changes or unverified host evidence are permitted. Candidate bindings stay valid only within this class.
