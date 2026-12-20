# Agent entry point

Proposed shared publication queue: see [PUBLICATION_QUEUE.md](PUBLICATION_QUEUE.md). **Draft until the canonical policy is independently activated.** Once active, prepare authored proposals in inbox refs, never directly update main in routine work; the designated coordinator alone publishes sealed, exact-gate-validated batches. Canonical reservations, proof authorship, review independence and all existing gate/evidence obligations remain unchanged.

**Revision 5 claim handoff and review transport (effective only after protected maintenance activation):** all three actors use the [atomic claim handoff](PUBLICATION_QUEUE.md#actor-operations-only-once-active): bundle release of the current attempt and the next eligible reservation as ordered CLI-generated commits in a single reduced inbox request; never create a new reservation parallel to unresolved own tickets. Require zero own active claims after release and exactly one after the next reservation; do not begin the new proof before canonical publication/readback. The narrow asymmetric merge transports only independent, explicitly digest-bound candidate verification/acceptance events over disjoint newly sealed candidate additions. See PUBLICATION_QUEUE.md for all guards. No candidate payload reparenting, self-review, gate relaxation, or direct main writes.

Read `README.md` and `PAPER_PLAN.md` before working. Follow the actor-specific responsibilities and revision-bound review protocol. Start from the latest Git revision and rebuild the local catalogue. Never commit generated SQLite/Markdown projections, overwrite published events, or add new Lean audits. All actors create isolated candidate code under candidates/ before accepted integration; follow DOT_WORKFLOW.md and the mandatory REPORT.md template in candidates/README.md. Never attack a task reserved by any other actor, and never close a candidate without independent review and integrated release documentation.

Claude must follow CLAUDE_WORKFLOW.md, including the independent review and host validation rules. ChatGPT counterchecks Claude-approved catalogue revisions before release; proof obligations follow the shared consensus protocol.

ChatGPT must follow CHATGPT_WORKFLOW.md for DAG-based inventory, canonical catalogue updates, independent counterchecks and independent integration verification.

Read WORKFLOW_VALIDATION.md before any write: publication tiers and an active publication hold, scoped identities, conflict quarantine/repair, no rebase of unpublished event commits, single active Dot claim (no pending-candidate cap) and separate external peer review status.

Proof obligations: follow INTEGRATION_PROTOCOL.md (owner decision 2026-12-20). Dot, Claude and ChatGPT may each reserve, author, independently verify/accept, integrate and close; never verify your own proof or integration; disclose all proof authors, including reused drafts. Closure requires exact independent verification and resolved blocking children.
