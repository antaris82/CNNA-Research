# Queue revision 6 review evidence (offline only)

Draft commit: 7124f589c107c642caee5c61c8bbb417e96611e7
Tree: 2a397269e16e3c48dc27441cc4e02dd3a617ce38
Parent: PR #71 rev 5.1, 486d58bb2aa756a3e4a9ee51a7c1e7e53165368d
No fixture commits were pushed to any queue, canonical main, or control. The fixture refs in the bundle are for a disposable independent review checkout only.

## Actual checks
- queue-tests.log: 62 local Git orchestration/regression tests passed. The fixture gate scripts are deliberately stubs.
- test-workflow.log: 22 production task/workflow unit tests passed.
- dot_then_chatgpt.log: actual unchanged historical event gate on a combined two-candidate train, base 1078cd3561fa8d5d196db7c9e7feab494ce00dfb, target 8e897145f1de08f128fc0dfa6aaeea614831c45c, tree 04503b8e4df51a45ac7e8b9ee7712ffec22566fa, exit 0.
- late_after_reservation.log: actual unchanged historical event gate on the original ChatGPT candidate transported after both Dot changes, base f1e5b153d0e8a21af73a7395caabd8f543965850, target 10c4985ed464aec462360c85334bcac0bb48be40, tree 0924cdb9850d4bc9a6401f8145d19ade2f7a3bff, exit 0.
- atomic-handoff-cli.log + atomic-handoff-compose.log: generated the actual next reservation using production CLI before committing historical candidate and follow-up events, keeping HEAD at 1078cd35. Offline test-only new reservation; original candidate bytes unchanged. The reservation binds the earlier authored release as ordering dependency and published source commit. Exact composed target bc1ad1e4c27d323e902e6ce4092c01822085b8d9 under f1e5b153. atomic-handoff-production-gate.log: actual event gate exit 0.
- Both orders of the old candidates preserve their original final and per-commit bytes and produce the same tree 04503b8e4df51a45ac7e8b9ee7712ffec22566fa. Reverse-order transport identity checked via the new compose/check_composition functions; a separate production event gate was executed for Dot→ChatGPT, not the reverse order.
- historical-bundle-import.log: independently initialized disposable Git repository, fetched the exact historical prerequisite main and old inbox envelope, verified fixture bundle, compared the five imported refs byte-for-byte, full strict fsck passed. Full static maintenance validation of the draft was separately started; this snapshot of historical evidence claims no maintenance-gate result.

## Reproduce the exact historical tests
Use a full Git checkout containing the exact commits 3fd0fd0b (main at task start), old ticket envelope 7f34fd06 (ref publication/inbox/chatgpt/f3b09214f94b4689b4969d9dbdedfd13), original candidate target ad834bb3, and their reachable prerequisite objects. Verify SHA256SUMS before importing. In a disposable checkout:

    git bundle verify /absolute/historical-fixtures.bundle
    git fetch /absolute/historical-fixtures.bundle 'refs/heads/evidence/offline-queue-v6-7124f58/*:refs/heads/evidence/offline-queue-v6-7124f58/*'
    git fsck --full --strict
    git worktree add --detach /tmp/cnna-v6-dot-then-chatgpt 8e897145f1de08f128fc0dfa6aaeea614831c45c
    cd /tmp/cnna-v6-dot-then-chatgpt
    python3 -E -s -B knowledge/validate_event_publication.py check --base 1078cd3561fa8d5d196db7c9e7feab494ce00dfb --target 8e897145f1de08f128fc0dfa6aaeea614831c45c

Repeat the worktree and exact-target commands for the late and atomic targets listed above, using their respective bases. Verify the base, target, tree and exit markers from each actual run. For the offline author fixture, compare original candidate bytes to ad834bb3 and check the new claim base_commit and predecessor in atomic-handoff-cli.log. Never push these test refs or events to the publication inbox, main or control. The independent reviewers must validate the exact protected proposal and the later actual activation tree on current main (not treat these logs as reviewer approval).
