# Dot host request – canonical read-only catalogue replay for CL-392 / CL-393

Base `1f91a2127cb34fcc04724cb8ab4554310972d50e`, tree `302b5257d275d47a4ea4ddda203c3683c40347a0`, control `17da75d5bac2d36a994e74e15ed63b29cdd24469`, generation 1300 idle, active schema 1. Registration batch `2c9d9cc1b3bc4a568881a3e5c73cd4cd` STATIC_PASS_ONLY; gate log SHA-256 `3775d9f20bb868c107b5daeaa7ca2677548a3322bdd83ea3870bd53516a69f9d` independently read back. CL-392/393 newly registered, NOT_STARTED. There is no sealed candidate digest and this task is not candidate review. Exact author draft 60230e0dec520ab590abd8ba82955b2c480e9d43 is separate.

Purpose: capacity gap on Dot's virtual host (FGH full comparison build still running; around 597 MiB temporary and 149 MiB workspace free). On an already authorized host, use a clean isolated checkout of exact commit (check current main and control before and after; if advanced, explicitly bind actual newer revision instead of reporting stale proof as current). Verify tree, active policy, hold absence; read workflow docs; Python version and exit codes. Commands: `python3 knowledge/review.py rebuild`; `python3 knowledge/review.py dot-queue`; `python3 knowledge/review.py conflicts --assert-clear`. Read own Dot inbox/control history only; list active Dot claims, CL392/393 states, unpublished own requests and exact base. Preserve exact stdout/stderr and exit codes, hashes of input scripts, and compact verified projection; no protected source modifications, no writes to main/control/inbox, no claim or scientific decision on Dot's behalf, no auto-sealing or acceptance. Return evidence on immutable evidence/claude/host-result-* ref. If blocked by resource limits, preserve actual partial logs and stop.

Expected script SHA-256 hashes at pinned base:
- review.py `2e0eddcbd213dff8b05d99d187aa7f6a9237025ebefb849f3bb7692020924bba`
- review_identity.py `162eb4102218d98a599c4f64219b206826cf3367f265cd0e62629cec7f6f336c`
- publication_queue.py `940f9b079c40f5c019505634644bf50d97e443a6dff6769d7d04f9c498469673`
- task_workflow.py `2146b1ffd94e3b39748a49e401ccea0e86ce70192281fb240e627c68154edcc9`
- publication_queue_policy.json `901ed82fa56d64847881ffdb3bd1f279321785c964943c04f7a1adedb36106cf`
- BASELINE.json `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`
- registration catalogue event `df0b2df2f1ed4982871356ab95c0fec2.json` `87c1b1085893a8147692fcf953dc70cc820efc2319f2efefa12103b6e24b14e6`

This is strictly a capacity handoff for a read-only replay; a later actual claim and event-only gate are separate exact author operations. Do not copy stale gates, no concurrent coordinator action.