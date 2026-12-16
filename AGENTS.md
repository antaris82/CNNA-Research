# Agent entry point

Read `README.md` and `PAPER_PLAN.md` before working. Follow the actor-specific responsibilities and revision-bound review protocol. Start from the latest Git revision and rebuild the local catalogue. Never commit generated SQLite/Markdown projections, overwrite published events, or add new Lean audits. Dot may create isolated candidate code only under candidates/; follow DOT_WORKFLOW.md and the mandatory REPORT.md template in candidates/README.md. Never attack a task reserved by Dot, and never close a candidate without independent review and integrated release documentation.

Claude must follow CLAUDE_WORKFLOW.md, including the independent review and host validation rules. ChatGPT counterchecks Claude-approved revisions and candidates before integration or release.

ChatGPT must follow CHATGPT_WORKFLOW.md for DAG-based inventory, canonical catalogue updates, independent counterchecks and independent integration verification.

Read WORKFLOW_VALIDATION.md before any write: publication tiers and an active publication hold, scoped identities, conflict quarantine/repair, no rebase of unpublished event commits, single active Dot claim (no pending-candidate cap) and separate external peer review status.

Integration roles since 2026-12-13: follow INTEGRATION_PROTOCOL.md (Claude integrates; ChatGPT verifies the integration; no actor verifies its own integration). Claude may also author candidates for unreserved obligations; ChatGPT verifies and accepts them; no author verifies its own candidate.
