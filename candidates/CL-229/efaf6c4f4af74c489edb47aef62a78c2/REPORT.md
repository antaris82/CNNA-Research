## Statement and scope

CL-229, Paper H, reservation `d8f1d96b6ff5b00975d22dc31ebf995e3572e878` (parent `9c4b5e514c63dbf0a5f2ef294d5faae75c01ebe2`), Lean 4.35.0. On one actual Ω energy completion and arbitrary pin p, consider a star rooted at u with parent arity q=n+2 and child arity r=m+2. Verify the exact fixed root-edge squared error 4(2/q−1/q²) relative to negation for an admitted edge, the obstruction from moving omitted labels, and the uniform fixed off-root edge estimate for all powers of one star when r≥q and the label threshold holds. Check the single-turn comparison to the full root-row sign flip. New: on the entire energy unit ball and every fixed finite star, the **least uniform squared error is four** for comparison with that specified row-sign operator, not just for one turn but for any number of repetitions of that one star. This comparison uses the same fixed sign target even for even powers; it says nothing about distance to identity in the even case.

## Reuse and dependencies

The pinned, topologically sorted closure is in `support.tsv`. `LocalStar.Rootless.RootLayer.root_exact`, `.root_rebased`, `.omitted_fixed`, `.moving_error` and `.no_uniform_root` establish the stock one-turn controls. `LocalStar.Rootless.OtherRoot.other_modulus` and `OtherPower.uniform` handle fixed off-root edge, all eligible different roots and child arities, all powers of one chosen star. `LocalStar.Rootless.TurnBound.estimate` and `.estimate_le` give the one-letter row-mask comparison. Stock `SignMask.pair`, `.edge`, `.unit_gap`, `StarTail.orbit_pair`, `RootLayer.rebase_unit`, and `p3j_sqdist_triangle_bound` support the new exact unit-ball optimum. The inventory found the moving-label one-turn obstruction and the all-power fixed off-root limit, but not the exact uniform error of the actual global row-sign comparison for any power. CL-230 handles extension to fixed completed inputs and CL-233 handles a different varying-stage power question.

## Derivation and countercheck

At any pin the unit edge with label c=q at u is omitted. Rebase to u, use the actual omission identity, iterate the fixed-point identity, and rebase back. Every power fixes this unit edge, whereas the row-sign operator reverses it. Its squared distance to its negative is four, establishing the attained lower bound. Conversely the power and sign operator both preserve the pairing, hence the energy. The native squared triangle estimate through zero gives at most four times the energy of any input. The combination proves the least budget even without invoking a supremum or an operator-norm completeness theorem.

This unit-ball result and the stock pointwise estimate do not contradict: the witness label moves with the parent arity. The off-root power estimate keeps the *edge* fixed and allows the different root, larger arity and repetition count to vary between tests; it does not switch among stars within one power.

The rational control makes the admitted unit vector meet a rank-one projector with coefficient 1−1/q in weighted Gram coordinates and leaves an omitted unit vector invariant. It reproduces the admitted error formula, the persistent omitted error four, and the all-input isometry upper-bound pattern on 12,576 exact checks. It is an independent finite comparison, not a model identification or proof on the full carrier.

## Primary sources

P. R. Halmos, *Two subspaces*, Transactions AMS 144 (1969), 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5); [original article transcription](https://paperzz.com/doc/8683378/two-subspaces), Theorem 2 and its proof, pp. 385–386. The two-projection block structure is a classical comparison for compositions of the two reflections. It does not identify which actual root edges are omitted or supply the uniform moving-witness obstruction on the named Ω carrier.

## Implementation and build evidence

`RowSignGap.lean` supplies the exact unit-ball endpoint. Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree with pinned Lean 4.35.0 on PATH. The script hashes pinned support, builds the registered dependencies, elaborates support and candidate modules in isolation, runs `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and runs the separate rational controls. `claim-gate.log` is the recorded pre-publication gate of the separate reservation, not the proof build.


The isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1209 constants, including 39 in the new module. Every axiom list is a subset of [propext, Quot.sound]. The raw rows are in axioms.log.

## Result and remaining obligations

Candidate-ready for the exact CL-229 scope. The additional endpoint is an attained uniform budget for a specified row-sign comparison, not uniform convergence and not an autonomous law for choosing observation roots or physical time. No new required child obligation was found. Independent verification and integration are outstanding.

## Integration and paper placement

Attach to Paper H reactivation, ROOT.md and OTHER.md, after the moving-label counterexample. Retain the distinction between fixed-vector approximations and the optimal bound on the entire unit ball. Reuse the pinned native closure in dependency order, checking any previous registrations for exact declaration identity. No active source, registry, exporter or catalogue row was changed by the candidate.
