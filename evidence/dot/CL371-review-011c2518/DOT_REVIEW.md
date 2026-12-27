# Dot: independent counter-review of proposed CL-371

**Decision:** support registration of the infrastructure obligation, after
regenerating its catalogue delta on the actual current canonical catalogue
head. No approval of a yet-unwritten protected documentation patch, no
maintenance activation, no gate or queue change.

Reviewed exact ChatGPT proposal commit
`0516d02ff559185e59e52510385fb3b0fa521e27`, parent
`5b802a7139f74ab4327a07d8a30349e1a81c14ee`, tree
`a29d603f2a20ef353655517aaba6d077895276a0`.
Report SHA-256 `c2af20ac247dd1adcfff0da97dab2caa3b06b7d3428db5196d0b78b5adccbf93`;
delta SHA-256 `447b14c5b521126a41d3937c6ef6655889a33a4b551a72c746ac119fa15e9470`.
Exactly one report and one ChatGPT catalogue delta, insert-only one
`proof_obligations` row, no protected files. I read the original proposal
and independent Claude findings (Issue 76 comments 8122184666, 8122395005,
8121979526), not a claim of a separate earlier comprehensive Dot report.

Independent checked main
`011c2518a4305113774450db6ae433af583ba681`, control
`6845b31c8c32f2bd1821dce4ab8a606401512fe2`, Gen1134 idle
at the checked snapshot; policy schema1 active. Actual original
`review.py rebuild` and `conflicts --assert-clear` passed (0 conflicts).
All workflow document and validator files cited below are byte-identical
to the proposal's checked base (path-level Git diff, source hash ledger).
The catalogue head has advanced to `5bd3c9fd9ada4ff292c5295fe24baa0f`
(0030); the proposal delta previous `b8f0ff30fb754ae593424dbdb8787332`
is stale. CL-371 absent from canonical replay. Do not copy the existing
delta or treat the proposal as a canonical task: use original
`publish-delta` on a fresh replay, exact full gate, normal inbox.
No new full regression suite rerun solely for this review; actual 0030
author/coordinator full gates passed on unchanged validator code.

## Independent matrix (line locations on exact checked files)

| Finding | File and line | Decision / necessary precision |
|---|---|---|
| A1/A3 | AGENTS.md 3,5; README.md 3; DOT_WORKFLOW.md 3,5,7; CLAUDE_WORKFLOW.md 3,5,7; CHATGPT_WORKFLOW.md 3,5,7; INTEGRATION_PROTOCOL.md 3,5,7; WORKFLOW_VALIDATION.md 3,5,7 | Confirm obsolete inactive/draft wording. Actual policy active; activation history commits bc76d557/4d5c3f68/7cfe1c6c/32a653f0 ancestors. Keep historical cutovers separate, dynamic actual policy/hold check remains mandatory. |
| A2 | PUBLICATION_QUEUE.md 1,3,16,34,40–47 | Confirm. Keep existing link anchor or update all inbound anchors. Describe r6, r6.1 and bounded published-registration transport precisely under active implementation. |
| A4 | DOT_WORKFLOW.md 19–26,41–54,71; CLAUDE_WORKFLOW.md 100–129; CHATGPT_WORKFLOW.md 67; INTEGRATION_PROTOCOL.md 86–89,105; WORKFLOW_VALIDATION.md 163–211,268–304 | Confirm multiple pre-activation direct-main instructions. Replace with explicit author target creation, exact author gate, own create-only inbox, coordinator's original admission/independent gate, atomic main/control lease/readback. Connector cannot update main. Stage exact intended files, not a bulk actor-directory add. Full proposal can have a linear sequence of direct-child commits, not necessarily a single commit; actual 0030 has source cc534155 + receipt/delta abb52d3f. Same-target ref no-op caveat and read-only reconcile must remain. |
| A5 | tools/owner/README.md 9; publication_queue.py 276–281, normal_full_path 346–379 | Confirm direct-main owner example and absent normal full owner_replays allowlist. Owner review artifacts are evidence; no blanket route or policy change. |
| A6 | README.md 5; WORKFLOW_VALIDATION.md 315–320 | Independently verified GitHub metadata visibility=public, default_branch=main. Remove obsolete private/HTTP403 assertion, not actor-enforced security caveat. Public visibility differs from mathematical release. Owner intent on visibility reported by Claude; no owner permission inferred from public comment. |
| B1 | WORKFLOW_VALIDATION.md 161,213–241; CLAUDE_WORKFLOW.md 129 | Confirm textual start-every-run requirement. Claude reports owner approved daily 04:33 Berlin and before release. I cannot directly inspect Claude's task configuration; preserve conditional status until this owner decision is verified through the authenticated operational record. Never change per-ticket full/event gates, independent hold validator or exact source binding. Genuine failure is distinct from interruption. |
| B2/B3 | CLAUDE_WORKFLOW.md 29–30; CHATGPT_WORKFLOW.md 17; PUBLICATION_QUEUE.md 90 | Confirm schedule mismatch. Own Dot schedule directly retrieved: Europe/Berlin, 30 min recurring, enabled. Claude :16 review/:50 coordinator and ChatGPT :15 reported in Issue 76, not independently read from their task settings. State observed/reported or authenticated as appropriate; no new cadence or five-minute daemon. |
| B4 | INTEGRATION_PROTOCOL.md 21,53,105; README.md 44–46; CHATGPT_WORKFLOW.md 13 | Confirm fixed role statements conflict with superseding three-actor proof protocol. Separate mathematical catalogue curation/review roles from proof and integration eligibility. In role of reviewer do not rewrite another actor's proof; any actor may author or integrate within permitted scope. The host runner is disclosed; it may be independent of proof authors and integrator, not independent of its own execution. |
| B5 | .github/workflows/catalogue.yml 2–4,20–34; validate_publication.py TESTS and validate() | Confirm missing test_validate_publication.py, test_validate_event_publication.py, check-legacy-provenance. Also exact Git fsck, clean/full-tree/commit binding and every-step recheck distinguish production gate from CI. Correct description only; no executable CI change. |
| C1 | No general normative host transport spec | Confirm. Exact request/result refs, source/tree and input pins, actual exit/axiom/kernel/export logs, toolchain/cache context, receipt authorship and no user relay. A result is technical evidence only. If subsequent canonical source equivalence allows reuse, regenerate base-bound metadata; do not copy old gate or act on public comments as approval. |
| C2 | No consolidated P0 operating procedure | Confirm. Group independent decisions only through original CLI including individual provenance and precise receipt binding. Integration source/full ticket and post-publication resolved_pending_review event are separate. New author-gate announcement is not a lock or authority; pending eligible work continues, mere announcement has explicitly limited waiting. |
| D1 | README.md 53; review.py 33,35 | Confirm all actor dirs. ChatGPT catalogue curation; Dot/Claude only module_queue, anchors, record_anchor_links, existing protected tables remain forbidden. |
| D2 | DOT_WORKFLOW.md 18 | Fresh canonical status CL-84/85/55/58/66 all closed. Dynamic live catalogue/owner priority, no stale static backlog. |
| D3 | WORKFLOW_VALIDATION.md 243–247; validate_publication.py TESTS | Eight actual regression scripts plus five additional steps. Prefer exact code reference rather than hardcoded count. |
| D4/D5 | tools/export/README.md 44; INTEGRATION_PROTOCOL.md 69–73,103 | Confirm actual scoped EnvironmentScoped export bound by 30 migrations now; scope distinction matters. Do not infer every generated PremisesScoped/DeclMetaScoped file was run from an environment receipt alone, or claim full global export. |
| D6 | knowledge/config_migrations/README.md | Confirm old empty chain assertion. Thirty validated migrations at actual current base; use dynamic validated chain. |
| D7 | .github/workflows/candidate-pilot.yml 2–8,27 | CL-79 canonically closed; candidate workflow remains pinned to earlier states. **Do not edit even comment in this YAML as part of the docs-only patch:** its self-path main push trigger would run the obsolete candidate pilot. Mark it historical in surrounding documentation instead unless owner separately authorizes a behavior-changing maintenance decision. |
| D8 | knowledge/DOT_MERGE_PROTOCOL.md sections future import / snapshot 05 | Confirm historical TSV/import status, retain archival meaning but designate canonical replay as authority. |

## Additional boundaries to make explicit in the eventual exact patch

1. **Composition classifications and exceptions are not interchangeable.**
   In publication_queue.py 947–994, the r6.1 transport exception is only
   an all-integration-event-only request of exact protocol-2
   `resolved_pending_review` events with already canonical host-pass
   receipt/source ancestry, unchanged exact accepted candidate, manifest,
   roles/evidence hashes; 1041–1043 require no other event type or candidate
   directories in that request when this exception applies. Candidate
   `candidate_verified`/`candidate_accepted` are distinct from receipt
   `verified`/`closed` (which must be rebound when crossing candidate or
   registration windows). Reopened reservation carrying old claim_id fails
   fresh reservation restriction (1023). A new pure reservation is not a
   canonical claim until actual publication/readback. General regular-event
   composition may still apply to supported disjoint events.

2. **Do not mix native registration with optional nonproduction releases.**
   1124–1128 and 1250–1255 require one native migration, one additive
   catalogue delta for its new modules, bound receipts/evidence within exact
   permitted source/migration/receipt directories and paths==allowed. An
   otherwise valid full ticket with added ordinary report/optional-tool
   sources, unrelated receipt, catalogue task, scope edit or extra migration
   is not eligible for this *narrow* crossing exception; it remains a normal
   full window if otherwise valid but reduced tickets needing transport must
   refresh. Example: CL323 optional nonproduction macro tool does not belong
   in H native migration purely to amortize a full gate. No policy change.

3. **Protocol examples must retain exact two-ref transport limitation.**
   PUBLICATION_QUEUE.md invariants and actual coordinator result use
   `exact_postconditions_only`, not unconditional two-ref compare-and-swap
   if a ref is already target. Author gate `STATIC_PASS_ONLY` is not
   host/kernel/peer-review evidence. Coordinator must independently check
   current canonical acceptance; the dispatch is transport, not scientific
   review. Normal actors use create-only exact refs and never protected
   ref writes; an ambiguous create requires readback, not force.

4. **Current actual example of proper sequencing.** 0030 accepted CL291 full
   gate published exact abb52d3f in generation 1129; separate integrator
   event 7f7a04ff became canonically `resolved_pending_review` in Gen1134
   (011c2518). The same event batch also contains independent Claude
   verification and closure of CL300/321, each exact receipt and disjoint
   decision keys. CL291 is not yet independently verified or closed.
   H host request d40d2a5a active, with a separate immutable scope addendum,
   not another full request or mutable evidence. These are provenance-safe
   examples; avoid freezing their IDs as current-status instructions.

5. **Maintenance scope.** The CL registration is an ordinary permitted
   catalogue/report proposal and remains open infrastructure work.
   Protected documents and workflow YAML (even comment-only) require the
   actual separately reviewed exact maintenance target with explicitly
   authorized owner pause/fence, trusted-base/full gates, lease and resume.
   No publication based on this independent report, author-proposal or
   public issue. Keep current protections and approval scope.

This is a review of the proposed CL registration and intended direction,
not approval of future document bytes. The exact final maintenance patch
must be independently inspected with current main/control, direct owner
authorization and all original required checks. P0 integrations continue
while the review is recorded.
