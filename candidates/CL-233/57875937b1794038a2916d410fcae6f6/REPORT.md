## Statement and scope

CL-233, Paper H, Lean 4.35.0. Reservation `ccc840cbafecd1b6ba8e2a94b266249485482613`, parent `e9b8146798fe61816ca9dfb0b883ede5af57f4e6`. At each stage choose one star and raise its actual transported turn to any finite power; allow the root, arities and power to vary by stage. Verify reversal on the selected row, continuity of the completed energy pairing, and involutivity of every attained strong limit under the growing lower-arity assumption, without a bound on the exponent. New: a strict dyadic displacement of any fixed edge by the strong limit forces the selected root to settle on that edge's source. All other rows are then read unchanged for every input on this same completed Response carrier.

## Reuse and dependencies

The exact draft closure is pinned and ordered in `support.tsv`. `LocalStar.Rootless.PowerReverse.twist`, `.root_neg`, and `.power_symmetry` prove the finite reversal and selected-row matrix symmetry; they do not require that the range of that row be invariant under a finite turn. `OtherPower.uniform` bounds errors on fixed off-root edges without reference to the exponent. `PairLimits.both` and `.pair` pass the pairing and its preservation to the strong limit. `PowerLimit.symmetric_edges`, `.test`, `.involutive` and `.divisible` replay the arbitrary-power obstruction. `PowerLimit.fixed_if` deduces that an edge is fixed from the negation of eventual root settling; the new assertion obtains a positive settling witness under a strict observed gap and preserves the off-row coordinates on every input. Stock CL-229 concerns uniform distance from one specified sign on the energy unit ball and does not give a witness-dependent root threshold.

## Derivation and countercheck

`PowerRowLocalization.exact_threshold` uses the uniform off-root estimate at precision k+2. Once the lower arity reaches that bound, an off-root power is within squared tolerance epsilon(k+2) of the edge unit. If the measured stage output is also that close to the proposed limit output, the squared triangle estimate bounds the total displacement by epsilon(k). A strict larger gap excludes every other root. `witness_settles` combines the arity and convergence thresholds by their maximum, so the same root must be selected at every later stage. Two settling roots coincide by evaluating beyond both thresholds.

For any other row, `PowerLimit.fixed_if` fixes each of its edge units. Pairing preservation with a fixed edge gives equality of its output coordinate and input coordinate for an arbitrary vector, via `off_row`. `identity_without_settling` does not assume that a root is found; it shows that under a supplied proof that no root eventually settles, every attained strong limit is the identity. None of these proofs extracts a strict witness from a bare negation or decides an infinite schedule.

`control.py` independently tests rational surrogate reflection products and their exact reversals, a power-uniform fixed off-row probe bound, and the finite decision inequality. The two-row sign flip is an involution but violates one-row localization, illustrating that the new statement is stronger than involutivity. These controls are not Ω embeddings or kernel evidence.

## Primary sources

P. R. Halmos, *Two subspaces*, Trans. Amer. Math. Soc. 144 (1969), 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5), [article scan/transcription](https://paperzz.com/doc/8683378/two-subspaces). Checked Theorem 2, pp. 384–385, with the two projection block matrices under generic position. This contextualizes the two-reflection structure, but it does not supply the Ω off-root estimate, the growing-arity hypothesis, or a strong limit for variable powers. Its spectral construction is not used in the proof.

## Implementation and build evidence

Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree using Lean 4.35.0. The replay verifies draft hashes, builds registered dependencies, elaborates drafts and the isolated candidate, runs `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and runs an exact rational control. `claim-gate.log` is the gate of the separate reservation, not the proof build.

Isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1616 constants (33 in the new candidate module); every axiom list is a subset of [propext, Quot.sound]. The control ran 1,512 exact rational checks and a two-row negative control.

## Result and remaining obligations

Candidate evidence for the exact CL-233 scope. The attainable strong limits give only the identity if organized into a family divisible by internal squaring. The added localization criterion is conditional on a named strict witness and does not classify the attainable actions on the selected row; no blanket claim is made for weaker convergence, changing carriers, or products of multiple distinct stars. Mixed words and switches have their own entries (CL-231 and CL-234). No newly required child task was found. Independent verification and integration are outstanding.

## Integration and paper placement

Place within Paper H reactivation, POWER.md, after the fixed-edge test. Reuse the pinned native closure in dependency order, checking any previous registrations for exact declaration identity. No active source, registry, exporter or catalogue row was changed by the candidate.
