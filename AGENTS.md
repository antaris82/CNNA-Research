# Agent entry point

Read `README.md` and `PAPER_PLAN.md` before working. Follow the actor-specific responsibilities and revision-bound review protocol. Start from the latest Git revision and rebuild the local catalogue. Never commit generated SQLite/Markdown projections, overwrite published events, or add new Lean audits. All actors create isolated candidate code under candidates/ before accepted integration; follow DOT_WORKFLOW.md and the mandatory REPORT.md template in candidates/README.md. Never attack a task reserved by any other actor, and never close a candidate without independent review and integrated release documentation.

Claude must follow CLAUDE_WORKFLOW.md, including the independent review and host validation rules. ChatGPT counterchecks Claude-approved catalogue revisions before release; proof obligations follow the shared consensus protocol.

ChatGPT must follow CHATGPT_WORKFLOW.md for DAG-based inventory, canonical catalogue updates, independent counterchecks and independent integration verification.

Read WORKFLOW_VALIDATION.md before any write: publication tiers and an active publication hold, scoped identities, conflict quarantine/repair, no rebase of unpublished event commits, single active Dot claim (no pending-candidate cap) and separate external peer review status.

Proof obligations: follow INTEGRATION_PROTOCOL.md (owner decision 2026-12-20). Dot, Claude and ChatGPT may each reserve, author, independently verify/accept, integrate and close; never verify your own proof or integration; disclose all proof authors, including reused drafts. Closure requires exact independent verification and resolved blocking children.
