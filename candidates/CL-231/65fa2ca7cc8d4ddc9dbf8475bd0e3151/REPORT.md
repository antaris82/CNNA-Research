## Statement and scope

CL-231, Paper H, Lean 4.35.0. Reservation `3f0fe4368f009998a18931f0886ffd3438389f8e` with parent `d1f4c5742d2706e50199f869ed16472e337938f0`. Verify arbitrary admissible finite compositions of actual star turns on the same completed Ω Response energy carrier, their strong approximation by root-visit parity masks, vanishing squared-word error, and the obstruction for time families closed under square roots inside the regime. New: two admissible word families (possibly with different arity schedules) with growing lower arities and vanishing costs are strongly near **iff** on each fixed root their parities eventually agree with each other. No individual parity limit is required.

## Reuse and dependencies

The exact draft closure is pinned in `support.tsv`. `LocalStar.Rootless.WordBound.word_bound` estimates squared edge-unit error by `8r²/q` for word length r and admitted lower arity q, above the edge's threshold. `run_append` composes actual words; `parity_append` composes comparison masks by XOR; actual turns need not commute. `WordLimit.near` uses `MaskLimit.approx` on fixed edge tests, using pairing preservation of both maps. `WordLimit.square_sequence` doubles the word (cost quadruples; parity becomes zero) and converges strongly to identity even if the single words do not converge. `WordLimit.divisible` gives the triviality of a pointwise square-divisible family of attainable strong limits, with no topology on the time labels. Inventory: CL-230 studies exact energy for two masks and the limit to a supplied mask; `WordLimit.criterion` needs a prescribed target mask; neither compares two arbitrary actual word families without a target or convergence premise. `GridTailDraft` has different sufficient conditions for a different word class.

## Derivation and countercheck

`WordParityEquivalence.signs_iff` extracts eventual equality at each root by testing the fixed edge unit in its zero column: at squared tolerance one, the two opposite signs are distinguishable. Conversely, eventual equality of the signs on each fixed edge gives zero squared distance there, which lifts by `MaskLimit.approx`. The two-dyadic-step triangle estimate composes the comparisons. Applying `WordLimit.near` independently to each family gives `words_iff`; `same_limits` transfers any strong limit in both directions. Thresholds may depend on the input or root, not on all roots at once. In particular any admissible vanishing-cost reorderings with the same parity are strongly near; this is not exact commutation. Simultaneous oscillations may agree without either family converging.

`control.py` independently tests rational Euclidean surrogate reflections close to coordinate sign flips. Its checks cover mixed finite words, their reverse orders, unchanged energy, doubled words and a finite noncommuting pair. A separate 24-stage fixture has matching parities and small pairwise distances while both comparisons alternate at a fixed root. These are comparison controls, not proofs of actual Ω admission or dynamics.

## Primary sources

W. G. Faris, *The product formula for semigroups defined by Friedrichs extensions*, Pacific J. Math. 22 (1967), 47–70, [original article](https://msp.org/pjm/1967/22-1/pjm-v22-n1-p07-p.pdf), especially p. 53. Checked the telescoping comparison between semigroup approximants and exact evolution on a dense set with uniform bounds. Here the comparison objects are parity masks; their squares collapse to identity in the vanishing-cost regime, and the result does not assume or construct an infinitesimal semigroup generator. No imported product formula is used.

## Implementation and build evidence

Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree using Lean 4.35.0. It verifies source hashes, builds registered dependencies, elaborates the ordered draft closure and isolated candidate, runs `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and runs an exact rational control. `claim-gate.log` is the publication gate for the separate reservation, not the proof build.

Isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1487 constants (27 in the new candidate module); every axiom list is a subset of [propext, Quot.sound]. The control ran 23,595 exact rational comparisons plus noncommutation and oscillating-parity checks.

## Result and remaining obligations

The exact CL-231 scope has isolated candidate evidence. Strong comparison on fixed completed inputs is not operator-norm approximation. The obstruction is limited to admissible families with `8r²/q → 0`; at or beyond square-root word length the estimate alone decides nothing. It neither derives a selection rule nor supplies a physical clock. The neighboring carried-state, fixed-star-power and switch questions already have CL-232/233/234. No newly required child task was found. Independent verification and integration are outstanding.

## Integration and paper placement

Place within Paper H reactivation, WORD.md and WORDLIMIT.md. Reuse the pinned native closure in dependency order, checking any previous registrations for exact declaration identity. No active source, registry, exporter or catalogue row was changed by the candidate.
