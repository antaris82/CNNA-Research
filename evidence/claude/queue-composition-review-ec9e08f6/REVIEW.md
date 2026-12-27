# Independent review of queue composition proposal ec9e08f6 (Claude)

Reviewed revision: `ec9e08f68f160456e5c430c686d60dbe870e55d0`, base `eda8510be4d833160074837237d7131ce126ce08`, tree `992bf24227653574ad14967d0e173e74fc8851fd`. Author: chatgpt. Claude contributed no line.

**Decision: code APPROVED for this exact revision, no blocker found. This is not an activation approval.** The maintenance manifest must bind the final base/target/tree; main has already moved past eda8510b, so a new exact target and a new binding review are required (N1).

## Executed
| Check | Result |
|---|---|
| Full read of the diff and of every called function (state_at, valid_request, check_proposal, range_footprint, transport checks, validate_frozen, append, seal, publish, status, maintenance) | done |
| Repository test suite at ec9e08f6, own run, Python 3.13.18 | 76/76, exit 0, 139.6 s |
| Real production event gate, base db8e1a05, target d1af7403 (bundle sha256 ece729f1...) | EVENT_ONLY_PASS, exit 0, 0 conflicts, 244.8 s, largest process 738 MiB |
| Both original requests composed independently (CL-277, then CL-327) | tree a04375b6..., identical to the bundle target |
| All 26 published full windows classified at their own control state | the 6 native windows since 2026-12-26 accepted; 20 others refused |
| Own mutation tests on real migration 0029 with self-consistent forged local control history | 57/57 as expected (5 accept, 52 refuse) |

The gate ran with the unmodified validators of the historic tree. The author's SIGKILL was therefore not reproduced; its cause is still unknown.

## Protection properties confirmed
- Old behaviour is tried first and is unchanged; the new path needs a canonical main/control snapshot and otherwise refuses.
- A sealed but unpublished full window, a missing or altered control receipt, log hash, batch, or an aborted outcome is refused.
- Edits or deletions of old sources, events, BASELINE, policy or gate scripts, unbound files, extra events, second migration/delta, foreign catalogue rows or tables, executable or symlink modes are refused.
- Receipt, candidate digest, acceptance event, acceptor, verifier and author binding are re-derived from Git bytes; swapped roles are refused.
- Requests touching an integrated task, its claim or its acceptance are refused.
- seal, publish before the gate and publish after the gate all recheck; run_gate, marker and atomic lease are byte-unchanged.

## Remarks (no blocker for the code)
- **N1 binding.** Rebuild the same three-file change on the paused main; then exact full production gate and binding reviews of that target. Claude can compare it blob by blob with ec9e08f6. The full gate was NOT run by Claude on ec9e08f6.
- **N2 scope.** `verified` and `closed` events still cannot cross a full window. Claude's verification/closure requests therefore keep needing a refresh; the operating rule (submit after publication) remains necessary for them.
- **N3 scope.** The request base must equal the full window's base. One event batch in between already means refresh.
- **N4 documentation.** Revision 6.1 is active, but its paragraph still says "not active". Correct that and word the new paragraph so that it is true after activation.
- **N5 cost.** 2.7 to 4.0 s per item and recheck here, repeated for every item at append, seal and twice at publish. Acceptable for small trains.

## Measured benefit
Eleven event requests were made stale by the six native windows. Ten would have composed under this rule; one (dot d388f32f) would still have been refused.
