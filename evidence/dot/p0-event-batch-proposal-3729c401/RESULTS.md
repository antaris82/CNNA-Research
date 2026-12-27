# Test matrix and measured results (not an activation decision)

Exact source base: 3729c40195546f26a6139a15a03744ec7206fa0a. All commands here are harmless local test fixtures on historical immutable base, not genuine integration or review decisions. The live actor work continues independently.

| Observation | Result |
| --- | --- |
| Canonical original rebuild, instrumented inclusive wall time | 226.674 s, exit 0 |
| Original entities computation | 219.225 s (96.7%) |
| Original full event replay | 5.007 s |
| Actual seven-decision preparation with proposed cache (sum of command timings) | 303.037 s |
| Remaining six commands after first computation | 10.924–12.904 s each |
| Actual seven-decision batch including final independent original rebuild, input pins and checkout/staging | 550.282 s before cleanup; exit 0 |
| Fresh original rebuild and full DB projection comparison | 226.266 s, exact logical digest 5b42d7eb7b2f1f1b9bc167ca9e904059179c9d0474166c784240f980121dba50, 0 conflicts |
| Existing single-CLI seven command cost profile extrapolation | 14 × 226.674 = 3173.433 s (52.89 min), **not measured serial execution** |
| Same host estimated preparation acceleration | 10.47×, **extrapolated**, not a comparison of seven actually measured serial commands |
| Unmodified real event gate on disposable fixture commit | exit 0, EVENT_ONLY_PASS, exactly 7 new event files, no new candidates |
| Canonical stock workflow unit tests | 22/22 |
| Canonical stock event gate tests | 31/31 |
| Proposal parser negative controls | 11/11 |
| Proposal filesystem/atomic output negatives | 8/8 |

The unchanged gate was executed against exact local-only fixture target 2ec84a55a5ea41fcca2964353de162539d7279c2, tree a9025736cdc5683d6c611ab06bda7c013e85c753, gate log SHA-256 91a3075de935b810000c8ece73cb4fa496415f12d8c530567cfef59f8292701d. The fixture commit was never pushed or queued. No real candidate status was changed. The evidence branch contains **only** scripts, plans, log and hashes; no fixture decision JSON is placed in the repository's event stream.

The full original gate had a separate complete canonical rebuild, not a cached replay. The real production gate still must run on any actual reviewed and authorized target. A managed subprocess and polling are still necessary when the underlying full rebuild exceeds a platform tool wait limit. No claim is made that the total batch fits into 200 seconds, or that the isolated ChatGPT host achieves the same duration.

## Reproduction

Use an exclusive, clean, detached worktree on the exact base above, with full Git history available. No pushes. Files with .py.txt suffix may be copied outside the checkout as .py. For example, on the host:

- Set W to a private scratch directory containing the extracted proposal and create W/results with mode 0700.
- Place the canonical repository elsewhere; `python3 -E -s -B -u "$W/batch_proposal.py" --repo "$REPO" --base 3729c40195546f26a6139a15a03744ec7206fa0a --actor chatgpt --plan "$W/plan-seven.json" --output "$W/results/seven"`.
- Test-only output is NOT a publication request. For local fixture gate, create a private detached worktree on base, copy only the output event paths with hashes, commit with a clearly labelled TEST ONLY message and local test identity, run `python3 -E -s -B knowledge/validate_event_publication.py check --base "$BASE" --target "$FIXTURE"`. Remove scratch after recording result. Never push fixture history.
- Run the negative plan tests with the original canonical worktree at W/repo (test_plan.py imports that parser), and test_sandbox.py in independent scratch. Run the stock tests unmodified.
- A negative dependent batch intentionally fails on its third command. A nonzero exit is success **only if** the exact expected canonical error is present, the first two valid prefixes were actually emitted privately, the destination does not exist and scratch was removed. Do not treat arbitrary process failure as a passing regression.

Independent review must examine the code, especially the inventory dependency proof and scratch isolation, as well as the actual test logs before any protected workflow change. Production use is expressly not authorized by this artifact.

## Actual dependent failure test

On the historical CL359 candidate_ready state, using the original CLI through the prototype and the exact sealed candidate digest, a test-only Claude verification succeeded, followed by test-only acceptance on the same task. The third command deliberately supplied an incorrect 64-hex digest. The canonical transition raised `ValueError: verify exact sealed candidate` (process exit 1), after exactly two successful private emissions. The wrapper regression returned exit 0 only after checking no output directory, no temporary worktree, and no tracked/untracked mutation of the caller repository. See `dependent-fail.log`. This directly tests dependent order and whole-batch rollback, not just malformed argument rejection.

For audit of the precise seven-decision fixture, evidence-only copies of its event bytes are supplied under `fixtures/*.json.txt`, with original paths and SHA-256 in `seven-result.json`. These are **not events** and must never be copied into an actual author submission. They have test-only notes; the fixture commit raw content is provided in `fixture-commit.txt`. A reviewer may reconstruct such bytes only in an isolated historical test clone, verify the SHA-256 and exact tree, and then invoke the unchanged gate on the local fixture. No push.

## Actual original single-command reference

The unmodified standalone `review.py change` for the very same CL316 receipt, note and base returned exit 0 in **446.178 s**. All emitted event fields were exactly equal to the corresponding batch event after removing only the naturally fresh ID and creation timestamp (normalized event SHA-256 bb8ac8cbe0c4b1a4f47adbf814e240749fe644eb0b163693c37bfb6280494bbc). The first batch command took 231.731 s; each of the following six took 10.924–12.904 s. As a second explicitly extrapolated comparison, seven times the measured standalone change would take 3123.243 s, versus the observed 303.037 s for all seven batch commands. Actual end-to-end single-command reference and actual seven-command batch were measured; seven original serial commands were not separately executed. The final unmodified rebuild and event gate remain additional and compulsory.

The scheduled ChatGPT environment's latest report (#8114718689) says the managed streaming session canary was rejected there; the proposal reduces repeated rebuilds, but cannot supply a missing execution capability or guarantee that the first and final full rebuild fit a hard 200-s lifetime. Continue to fail closed, use only genuine supported execution paths, and keep transport/replay/gate wall times distinct.
