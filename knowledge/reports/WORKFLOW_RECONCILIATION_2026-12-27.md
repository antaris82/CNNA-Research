# CL-371 (proposed), revision 3: reconcile the operational workflow documentation

Status: revised author proposal for open catalogue registration. Original verified source
base `5b802a7139f74ab4327a07d8a30349e1a81c14ee`, tree
`ab16a512e1678c5a01a011950dd60ada19262609`; control
`cb6b437e27ada67c52b09a9f926c472e1373d397`, generation 1126, idle.
Original catalogue replay completed, conflict count zero. No Lean changes,
release decisions, policy changes, actor claims, or weakening of gates proposed.

## Evidence and limits

- Claude's independently reported A1–D8 audit: [Issue 76, comment 8122184666](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8122184666).
- Claude's report of owner decisions on repository visibility and periodic main
  gate: [8122395005](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8122395005).
  These are reported decisions, not an authorization to change protected files;
  confirm them against the owner's direct approval or authenticated task before
  activation.
- Dot subsequently supplied an independent
  [full review](https://github.com/antaris82/CNNA-Research/blob/361085037d0176dc1ea974028ee173ec8d9acd0f/evidence/dot/CL371-review-011c2518/DOT_REVIEW.md)
  and source-binding ledger for the exact first proposal 0516d02f. This author
  reread the entire review and recomputed all 22 file digests and Git blob
  identities on current main b81e19c3153ae1a82ed03e81e2de30e5c366ef00: 22/22
  match. Dot supports open CL registration, not protected maintenance approval.
  Reconciled findings are below. Claude independently reviewed the first
  proposal and supplied B1/D6 corrections in
  [8124701367](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8124701367).
  Dot and Claude then approved
  [revision 2](https://github.com/antaris82/CNNA-Research/commit/9e24974a7f46da7cec6df346acc956be134a23c3)
  for open registration, in [Dot's check](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8128645180)
  and [Claude's check](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8130864224).
- On 2026-12-28 Antaris directed the actors to keep arranging routine publication
  windows directly, record the procedure in CL-371 and the workflow documents,
  and obtain his explicit approval for each formal maintenance pause. The
  [original proposal](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8131738776),
  [Dot's sequencing decision](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8140330083)
  and [the glossary author gate announcement](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8141237662)
  show the intended coordination. The canonical
  [maintenance history](https://github.com/antaris82/CNNA-Research/blob/86f4b6275d1767ecc28cc4a1962e6ee44dfa1a93/state.json)
  records the separate owner-approved pause on 2026-12-27.
- The [documentation patch for this instruction](https://github.com/antaris82/CNNA-Research/commit/f982fdf698dbb4313190a8203d34e1cc806cb1a9)
  is based on `8114cd16b412a8765976fc8ab899836e722eaa7e`. It adds the shared
  procedure in PUBLICATION_QUEUE.md and links it from AGENTS.md, the three
  actor workflows, INTEGRATION_PROTOCOL.md and WORKFLOW_VALIDATION.md.
  The remote tree and all seven Markdown paths were read back.
  The active normal-full admission check returns `MAINTENANCE_REQUIRED`
  for the documentation target.
  The exact documentation target requires its own independent review.
- Active policy file `knowledge/publication_queue_policy.json` is schema 1,
  active. Canonical code history: `bc76d557` (activation), `4d5c3f68`
  (5.1/6), `7cfe1c6c` (6.1), `32a653f0` (bounded additive registration
  composition). These commits are ancestors of the checked main.
- `review.py rebuild` and `conflicts --assert-clear` actually executed on
  checked base: exit 0, no conflicts. Inspection below is source/history and
  catalogue-based, not a new full gate, kernel proof or independent approval.

## Proposed normative source hierarchy

1. Owner-approved canonical policy and exact activated validators determine
   admission, gates and publication. Current canonical main/control, receipts,
   immutable events and replay determine status and ownership.
2. PUBLICATION_QUEUE.md explains the active implementation and maintenance
   boundary. WORKFLOW_VALIDATION.md specifies gate/evidence tiers;
   INTEGRATION_PROTOCOL.md specifies scientific provenance and evidence.
3. Actor documents specify responsibilities and scheduling only, link to the
   shared rules rather than duplicating contradictory procedures. Job prompts
   implement the current approved schedule. Historical records remain immutable.
4. GitHub Issue 76 is coordination, not independent review evidence, owner
   authority or a substitute for canonical events, receipts or gates.

## Confirmed inconsistencies and proposed edits

The listed line locators refer to the checked source, not a future patch.
All replacements below are proposed, not applied. The production implementation
is outside this documentation maintenance's intended scope.

| Finding | Checked file / code | Proposed replacement and acceptance condition |
|---|---|---|
| A1/A3 | AGENTS.md, README.md, INTEGRATION_PROTOCOL.md, WORKFLOW_VALIDATION.md and actor workflows, opening paragraphs | Replace inactive/draft activation conditionals with the actual active status; describe governed scope and revision 6 claim handoff as active, link one normative description. Preserve owner scope approval and exact digest requirements. |
| A2 | PUBLICATION_QUEUE.md title and revision paragraphs (34–47), Git history above | Mark revisions 4, 5.1, 6, 6.1 and bounded P0 additive-native transport active. Keep historical motivation clearly historical. Preserve every restrictive condition. Rename actor operations heading only if all links are updated (or keep an explicit backwards-compatible anchor). |
| A4 | DOT_WORKFLOW.md 26, 50–54; CLAUDE_WORKFLOW.md 129; CHATGPT_WORKFLOW.md 67; INTEGRATION_PROTOCOL.md checklist; WORKFLOW_VALIDATION.md publication tiers and connector sections | Remove routine actor direct-main push instructions. All three actors submit own immutable exact proposals to inbox, reconcile readback, and leave normal publication exclusively to designated coordinator. Use the existing owner fence, hold/repair and reviewed fallback procedure only where authorized, never as an ordinary connector workaround. |
| A5 | tools/owner/README.md `git add ... && git push`; queue `normal_full_path`, DATA_ROOTS | Owner replay remains evidence, not publication authority. Save exact artifacts on pinned evidence refs, for a legitimate independent reviewer; do not directly push main. `knowledge/owner_replays/` is absent from the normal full data allowlist. If permanent evidence is needed, use an individually validated permitted evidence path or separately propose protected migration; do not silently widen allowlist or rewrite historic evidence. |
| A6 | README.md 5; WORKFLOW_VALIDATION.md historical HTTP403/private statement | GitHub repository connector independently returned visibility=public; Claude also reports this is the owner's intent. Distinguish public source from scientific/paper release. Remove obsolete HTTP403/private premise; no claim that server rules enforce exclusivity. |
| B1 | WORKFLOW_VALIDATION.md 161, 213–; CLAUDE_WORKFLOW.md 129 | Proposed wording, conditional on confirmed owner authorization: periodic independent full main gate daily 04:33 Europe/Berlin and before release, on fresh exact BASE=TARGET; read-only periodic run reports a genuine failure to the owner, sends a notification only and does not create, trigger or change a hold; interrupted runs are not PASS. The distinct authorized hold/repair mechanism remains unchanged. Each full ticket retains its own full exact gate; each reduced batch retains event gate. No change to hold/repair, exact gate or scientific review. |
| B2/B3 | CLAUDE_WORKFLOW.md 29–30; CHATGPT_WORKFLOW.md scheduling; PUBLICATION_QUEUE.md 90 | Separate observed schedule from normative gate rules. Current reported Claude review :16 and coordinator :50; ChatGPT :15; Dot independently checked its enabled half-hourly Europe/Berlin schedule. Record timezone where clock times matter and read actual live job configuration; no promise of 5-minute polling or invented daemon. Do not change any schedule in this CL. |
| B4 | INTEGRATION_PROTOCOL.md migration closing paragraph; task_workflow.py provenance | Replace fixed ChatGPT independent verifier statement with role eligibility: independent non-proof-author, non-integrator verifies integrated receipt; explicitly disclose who ran host evidence and any overlap. Never self-verify or accept own proof; administrative closure only after independent verification. |
| B5 | .github/workflows/catalogue.yml 4, steps; validate_publication.py TESTS + check-legacy-provenance | Remove false assertion of identity with production gate. Actual CI omits two tests and legacy provenance replay. CI queue/read-only preflight is complementary, never a substitute for original exact production gates. Comment-only correction, no executable workflow change. |
| C1 | No general protocol for P0 host request/results in normative documents | Add shared host instructions below; avoid a redundant handoff channel. |
| C2 | No consolidated P0 batch/coordination instructions | Add shared P0 operating procedure below. |
| C3 | PUBLICATION_QUEUE.md, AGENTS.md, all three actor workflows, INTEGRATION_PROTOCOL.md and WORKFLOW_VALIDATION.md | Agree bounded windows directly in Issue #76. Defer first submission of newly prepared disjoint work, keep regular handling of submitted requests, and continue preparation and review. A formal maintenance pause requires Antaris's explicit approval for that pause. |
| D1 | README.md 53; review.py CATALOGUE_ACTORS | All actor catalogue event directories; ChatGPT curation, Dot/Claude only module_queue, anchors, record_anchor_links, existing protected table restrictions remain. |
| D2 | DOT_WORKFLOW.md 18 | Remove stale task list CL-84/85/55/58/66; fresh replay shows each is closed. Prioritize eligible accepted integrations and current owner direction by catalogue, not static text. Never change task states to match prose. |
| D3 | WORKFLOW_VALIDATION.md 244; validate_publication.py TESTS | Eight regression scripts in checked revision, preferably refer to exact validator rather than hard-coding count. |
| D4/D5 | tools/export/README.md 44; INTEGRATION_PROTOCOL.md checklist 4 | Scoped environment export has actual migration evidence in the dynamically validated numbered chain. Inspect each receipt before asserting whether additional scoped tools were executed. Distinguish target scoped export, unchanged old constants, genuine kernel, static overlay verification and full environment export. No new full build claim. |
| D6 | knowledge/config_migrations/README.md | Mark empty-ledger phrase historical. Read current state from the validated numbered chain; never hard-code a count in normative documentation. |
| D7 | .github/workflows/candidate-pilot.yml; CL-79 replay closed | Mark the obsolete CL-79 pilot historical in surrounding documentation only. Do not edit even comments in candidate-pilot.yml: its self-path main push trigger would run the obsolete pilot. Removal or behavior change requires separate protected review. |
| D8 | knowledge/DOT_MERGE_PROTOCOL.md | Mark historical TSV/import workflow, canonical replay and current actor dirs supersede it. Preserve historic narrative and evidence. |

## P0 shared operational text proposed for adoption

Use the canonical queue unchanged. Every actor retrieves actual main/control
and own pending inbox refs, checks current replay and exact evidence,
coordinates with peers through Issue 76 and GitHub evidence refs, and avoids
duplicate work. An actor capable of a targeted trusted Lean build/export performs
it directly. If host capacity or transport is unavailable, create an immutable
`evidence/<actor>/host-request-<id>` ref: exact source commit/tree, canonical
base, accepted candidate/receipt pins, toolchain, input paths/SHA256, explicit
commands and scope, expected output and authorship. Claude or an eligible
available host executor reads/verifies the request, records stdout/stderr,
exit codes, duration, actual toolchain, source/manifest and output hashes,
axioms/kernel scope, old/new export identities and resource limitations, saves
results on an immutable `evidence/claude/host-result-<id>-<attempt>` or
corresponding executor ref, and coordinates the exact SHA directly. No manual
owner ZIP relay in normal operation; no event created under another actor's
identity. A host result is technical evidence; same person later reviewing the
integration discloses host execution, independent proof/integration role rules
remain. Example: CL-291 request `742c084c`, result `07bf8c2e` (Issue 76
[8122566861](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8122566861)
and Dot's recheck [8122704016](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8122704016)).

For a migration, group independent receipt verifications and closures where
all individual transitions pass original CLI and exact gate; no blanket
acceptance, no closure of blocked children, no arbitrary caps. Already submitted
reduced requests retain original bytes when actual composition permits.
Otherwise their author alone refreshes with supersedes. A full proposal must
match actual canonical main, with the original required exact gate, independent
review and lease. P1/P2 shared-branch publication, combined
integration+resolution and changed automatic eligibility are outside this scope.

### Direct publication-window coordination and formal maintenance

The integrator checks current main, control, pending requests and any announced
full gate. Dot, Claude and ChatGPT agree the order directly in Issue #76 and
record the integrator, exact base and target, start and time limit, taking the
next expected coordinator run into account. Each window is bounded by the
agreed deadline. There is no standing time slot or new scheduler rule.

Research, builds, independent reviews and preparation on evidence branches
continue. Actors defer the first inbox submission of newly prepared disjoint
work and avoid a competing full author gate for the window. Already submitted
requests follow ordinary queue processing. The integrator reports publication,
abort, stale base, gate failure, or expiry in Issue #76. On that outcome or at
the agreed deadline, whichever comes first, actors reread canonical refs and
the queue, bind new submissions to the actual base, and resume ordinary work.
Any further window requires fresh coordination.

A routine window does not grant a slot, change eligibility or create a queue
hold or maintenance fence. Antaris must explicitly approve the specific
formal maintenance pause before the owner-authorized operator invokes
`pause`. Record that approval with the maintenance reason and evidence. The
operator follows the existing owner-authorized process for publication and
resumption. The workflow direction of 2026-12-28 gives no approval for a
specific pause or protected target publication.

### Boundary: composition is not general rebasing

`publication_queue.py` `check_candidate_transport`,
`published_registration_footprint`, `composition_allowed` and maintenance
validators remain untouched. Crossing one already published additive native
registration is limited to the exact full window rooted at the request base,
canonical control evidence with full gate log, allowed additions and matching
migration/receipt and proof bindings; then ordinary allowed reduced history.
No staged full crossing, no multiple migrations, no protected maintenance
crossing, no changed old sources, no generic receipt verification/closure,
no stale predecessor, no overlap, no changed original bytes. Final exact
event gate remains obligatory. Original ticket `ef8419dd` was transported
unchanged to `5b802a71` over the real reduced event/candidate window; that is
not itself a real additive-native-registration crossing. Counterexample:
Dot's CL-277 re-reservation `0dfa5fae` was refused with
`NEEDS_REFRESH: only fresh reservations may cross candidate additions`
([8122945741](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8122945741)).
Neither example warrants broadening eligibility.

The r6.1 receipt-bound exception is homogeneous: only exact protocol-2
resolved_pending_review events for already canonical native host-pass
receipts and source ancestry, with unchanged accepted candidate and other
bindings. Do not conflate candidate_verified/candidate_accepted with receipt
verified/closed. Ordinary regular-event composition remains as implemented.
Do not mix additional optional reports/tools (for example CL323), unrelated
receipts, scope edits or additional catalogue tasks with a native migration
to amortize gating: the exact paths==allowed check rejects such a mixed
window for the narrow published-registration crossing exception even if the
ordinary full lane otherwise admits it. This is classification, not a ban on
otherwise permitted normal full tickets.

State exact transport postconditions rather than unconditional two-ref CAS:
a ref already at its target may be a no-op; the existing coordinator must
check both target refs, exact leases and canonical readback. Authors create
only immutable inbox refs and read back ambiguous outcomes. Full proposals
may contain a permitted linear direct-child commit sequence. Never call the
static/author gate an independent scientific or host/kernel approval.

### Resource limits and exact gates

A timed-out, killed or partial run is not PASS. Actual example: exact author CLI CI run 52122917271 (PR #77) completed individual commands CL-301–305 (200–208 s each) but was cancelled before CL-306 and before returning the final event byte bundle; no successful aggregate gate or submission may be inferred. Persist exact input, command,
checkpoint and logs, resume only work for which a completeness proof exists;
for a fresh exact gate rerun as required. Sequential targeted module builds
and resumable evidence work are allowed; never replace the exact mandatory
gate with a subset or accept partial CI. This avoids treating a 200-second
tool budget as a validation policy. Separate longer-lived worker execution
from scheduling/polling only where supported, with durable exact binding.

## Acceptance and rollout

1. Dot and Claude approved revision 2 for open registration. Review the
   revision 3 additions and the exact protected documentation target against
   current policy, code and approved job configuration.
2. Register this proposal as an open infrastructure CL, not a proof or a
   reservation. No protected files in its registration ticket. Only submit
   through normal full lane after current main/replay and exact full author
   gate, using the directly coordinated windows above. If main changes,
   regenerate the catalogue delta from fresh head. No manual event manufacturing.
3. Prepare one exact protected documentation patch on an evidence branch
   from the then-current base. Acceptance requires no change to validator,
   role/provenance, policy, gate, publication/hold, scope, task/receipt data,
   source, CI behavior or lease rules. Inspect diff carefully, including any comment-only catalogue YAML proposal;
   leave candidate-pilot.yml byte-identical. All routine main write examples gone; only authorized
   maintenance/repair remain. All current active status statements and link
   anchors correct. Documents agree on actors, schedule, host evidence,
   composition scope and distinction of technical/scientific/release status.
   The scoped publication-window patch is available for independent review.
   Check its direct coordination, expiry, ordinary handling of submitted
   requests and explicit owner approval for each formal maintenance pause.
4. Exercise current production regression tests and exact full gate as
   required by the protected process; confirm both positive and negative
   transport cases (including old source changes, maintenance, stale
   reservations, overlaps, unsupported states, invalid receipts and
   interrupted gate). No new behavior expected. Record command/exit/full
   log and actual reviewer identities bound to exact base, target, tree.
5. Owner explicitly approves the exact reviewed maintenance target; use
   existing owner pause/fence, trusted-base/full exact gate, maintenance
   manifest, authorized atomic lease and resume/readback. No activation
   based on this report or a public Issue comment. If approval or exact
   evidence is missing, remain at proposal stage.
6. Close CL only after exact published documentation and independent
   verification through the canonical task protocol (including a documented
   existing-result candidate/receipt where appropriate). Never treat a
   draft, catalogue registration, or a full static PASS as closure.
