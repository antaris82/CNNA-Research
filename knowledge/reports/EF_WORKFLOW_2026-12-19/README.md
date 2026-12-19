# Review handoff for E, F and the bridges

**19 December 2026 · base `fcfa0ab7754f898dc3fe22afba1829be82636fbe`** · [Paper plan](../../../PAPER_PLAN.md) · [Reference guide for the entire series](../PAPER_INTERFACES.md)

Start with [the 16 submitted profiles](PROFILES.md) for claims already integrated, or [the 66 new tasks and their Lean sources](TASKS.md) for research awaiting adoption. The two sets have different review paths. The current database obtained from a clean checkout takes precedence over dated reports.

## What to do next

| Work | Evidence | Next action |
|---|---|---|
| P139–P154, selected endpoints of CL-99–114 | [Statements, exact source lines and receipts](PROFILES.md) | Claude reviews each revision and its scope. ChatGPT counterchecks after that review. The integrations remain closed. |
| CL-115–126 | [Conditioning, event identity, residuals and clocks](../PAPER_E_CANDIDATES/HANDOFF_REVIEW.md) | Adopt the corrected sources. Use the supplied replay evidence and retain the conditional inputs. Never run a historical registration script to recreate these IDs. |
| CL-127–171 and CL-178 | [Meaning and dependencies](../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/EF_ENDPOINTS.md) · [Source hashes, theorem names and build order](../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/EF_DRAFT_INDEX.tsv) | Follow the file imports. Share the scalar and window helpers. Reserve only the precise task to be adopted. |
| CL-172–175, CL-179–180 | [Read protocols and O6](../EF_D2_BRIDGE/2026-12-19/README.md) · [Finite budget](../EF_D2_BRIDGE/2026-12-19/budget/README.md) · [Seven original Dot reports](dot/README.md) | Check the signed phase and schedule bounds, budget and two-gap hypotheses separately. |
| CL-176–177 | [Old applications and remaining steps](legacy/LEGACY_DRAFT_REVIEW.md) · [121-statement map](legacy/LEGACY_DRAFT_MAP.tsv) | Prove convergence and identify the actual limit before applying the abstract support test. |
| Cross-draft import | [Joint native import and axiom check](joint/README.md) | Check the shared environment again at adoption, especially after renaming or moving modules. |

Use the [role instructions](../../../CHATGPT_WORKFLOW.md) and [integration protocol](../../../INTEGRATION_PROTOCOL.md). In a clean, synchronized full repository with the required evidence history, inspect the projection from the repository root.

```sh
python3 -E -s -B knowledge/review.py rebuild
python3 -E -s -B knowledge/review.py conflicts --assert-clear
python3 -E -s -B knowledge/review.py status record P149
python3 -E -s -B knowledge/chatgpt_queue.py
```

For an open task, first check its current reservation. An eligible author (Claude or Dot) reserves it, adopts the relevant unsealed sources in the claim directory, supplies the missing proofs or boundaries, runs the required checks and seals that exact candidate. A Dot submission is reviewed by Claude. A Claude submission is reviewed by ChatGPT. Use the ordinary integration and independent verification path. No new task was assigned, sealed or integrated here. No prior release was amended. An isolated Lean proof can cover only part of its registered target.

## A single construction per paper series

[The reference guide](../PAPER_INTERFACES.md) covers F0 and its separate proposed addendum, A, B, C, D1, D2, E, F and the evidence artefact Z. [Shared declarations](../PAPER_SHARED_ANCHORS.tsv) have a single proposed place of exposition. Refer to the released source result with its actual domain, inputs and formula. Keep the local symbols and any additional hypotheses beside the application. Use final theorem numbers only when the cited edition has them.

For example, D2 introduces the prepared outlet. E uses its signed contact law, fixes the incoming slot, and studies the monitored pair. F can work from E’s two labelled energies and their difference at the specified tick. A new counter or threshold in F needs its own justification. The local/global bridge connects carriers. An E/F bridge relates observations to histories. The GF1–5 feedback questions span D1, E and D2. They do not define F.

## What is new in the mathematics

* **CL-176 and CL-177.** The finite preparation uses the last uncrossed index for both register cuts. The draft bounds the squared error at the finite parameter. The separate scalar criterion distinguishes exact support from dominance. A small-arity control has normalized left weight 9/10 at P=2. A right-dominance estimate cannot be imposed at every finite arity.
* **CL-178.** Two inputs already obstruct one pairing-preserving step that implements both the three forward contacts and the later fixed return on the specified carrier. An enlarged state with a clock or a simulation of just the measured outputs is a separate question.
* **CL-179.** The sum of positive reference changes over 2N increments of the two-tick orbit (4N adjacent ticks) is bounded below by N a²β⁴. At fixed arity and positive fixed gain this eventually exceeds any finite budget. It rules out charging each such increment to fresh disjoint output energy under those hypotheses. It says nothing about a reversible read of the same stored energy.
* **CL-180.** For the specified two-round return and the two selected gaps the forward weights are positive and the reverse weights are zero. Test the denominators before comparing ratios. This rules out the proposed positive two-way balance on that arm. Other dynamics or thermal models are outside the test.

## Inventory and provenance

[The integration matrix](INTEGRATED_ANCHORS.tsv) lists all 706 registered anchors in 41 modules for CL-99–114. The 66 selected theorems have a profile ID. The `reached_from` column follows the union of `typeDeps` and `valueDeps` transitively within the 16 scoped exports, including intermediate generated constants, starting at each selected theorem. It reaches 337 of the 706 anchors, including the 66 seeds. A dash means no path in this restricted graph. Its 369 other anchors include 304 theorems. Neither graph reachability nor absence of a link establishes novelty, redundancy or a new proof obligation.

The sources from [PR 55](https://github.com/antaris82/CNNA-Research/pull/55) at `c74e042`, [the trace handoff](https://github.com/antaris82/CNNA-Research/commit/dda5e92de2145e1a1761a147498c3b77ca500bdc) and [PR 65](https://github.com/antaris82/CNNA-Research/pull/65) at `5aa41e1` have been reconciled against the main catalogue. The cumulative source supersedes the overlapping intermediate PRs 62–64 for this handoff. Do not apply those branches’ historical catalogue deltas or register the same tasks again. For CL-168, blank tail coordinates remain blank under the fixed return alone. For CL-169, compare opposite signs at equal nonzero magnitude. Earlier wording obscured these two tests.

The [Dot source table](dot/SOURCE_MAP.tsv) binds 14 archive occurrences to 12 distinct Lean sources. Eight were already present in the cumulative branch. Four were added from the archives. The [legacy map](legacy/LEGACY_DRAFT_MAP.tsv) preserves the difference between identical statements, renamed results, conditional transfers and related results. The historical comparison drafts remain separate from native builds. The [paper gate](../../../PAPER_PLAN.md) applies independently of source provenance, isolated replay and registration.
