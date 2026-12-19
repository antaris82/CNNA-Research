# Regional access and the recording cost

**Paper H / CL-280–282; analytical comparisons and unsealed native draft.** Continuation of the [collective phase clock](../active_reference/README.md) and [actual weighted group](../triple/GLOBAL_TIME.md). No acceptance, integration or release.

| Obligation | Evidence | Review boundary |
|---|---|---|
| CL-280 | [REGIONAL](REGIONAL.md), [PROGRAM §1](PROGRAM.md) | Verify row-contrast operator bound, weighted chain estimate and cofinal capture of every fixed orbit. Check finite spectral-quadrature routing via actual turn synthesis and a fixed harmonic sector on compact horizons; check failure of a fixed program at late times. Time-independent energy threshold is a criterion, not a physical selector. |
| CL-281 | [RegionalWriteDraft](RegionalWriteDraft.lean), [PROGRAM §2](PROGRAM.md) | Native pairing split and orthogonal-record energy budget for one common actual word. Finite phase separation consequence on the conditional group is analytic. No single outcome. |
| CL-282 | [REGIONAL §5](REGIONAL.md), [PROGRAM §3](PROGRAM.md), [LITERATURE](LITERATURE.md) | **Open**: derive feedback selecting regional refinement and writing a protected phase-distinguishing record, including dynamics of coherence restoration. No supplied external clock or unexplained probe state, switching, tensor factor, collapse or sequence. |

## Validation

The new native module imports WordBoundDraft, uses real named harmonic completion pairings and literal schedules, and has seven public theorems. Isolated Lean 4.35.0 compilation and leanchecker -v RegionalWriteDraft passed using the previously built prerequisite closure; every theorem's printed axioms are [propext, Quot.sound]. See the exact logs in validation/. This is not a new whole-project build, a fresh replay of all earlier drafts, or an independent review.

[Finite control](regional_check.py) checks explicit small row trees (15 comparisons; maximum absolute discrepancy 2.78e-16), truncated weighted-chain propagation (40 checks at four times), and finite real effect routing (48 checks; maximum absolute discrepancy 1.53e-15). These are independent numerical controls of formulas, not simulations of the actual native turn words or tests of an infinite limit. The analytic proofs do not depend on these samples.

**Continuation:** [Monotone reference and regenerative comparisons](../monotone_reference/README.md); the CL-282 autonomous implementation remains open.
