## Statement and scope

CL-236, Paper H, Lean 4.35.0. Reservation `cc2365a8fe968da970696e0eff58eb5731169a35` (parent `ff02b0ba2ca4820dbd2019230eea5b9eae07feda`). The fixed joined stars prescribe two regional outputs, on the larger region U and the smaller shared region P. Verify the exact minimum of the unweighted sum of squared regional errors and characterize every minimizer on the actual Ω completion. Replay the discarded packet and the example where the full mean is suboptimal on the sibling sector. New: total excess e above the minimum bounds the squared error of the U read by e and of the shared read by e/2, in the native formulation without division. The two regional deviations give an exact total-budget criterion.

## Reuse and dependencies

The pinned draft closure is in `support.tsv`. `LocalStar.Rootless.SharedConflict.excess`, `.attained`, `.minimizing_iff`, and `.shared_target` give the minimum and its full fibre of minimizers. `.packet_no_gap`, `.sibling_free`, and `.sibling_cost` check the differing sector effects on actual preparations. `JoinedStar.shared_read` proves that P composed with U equals P, and the registered `omegaHaarCompletion_reminimize_energy_le` proves contraction on the same carrier. CL-235 compares two full targets, or both projected onto the same cut, rather than a sum of losses on nested unequal regions. Original ChatGPT workstream draft: `SharedConflictDraft.lean`, introduced at [48d61d2](https://github.com/antaris82/CNNA-Research/commit/48d61d2d044844c3ef486887dac4d04d940f2f2e). Dot developed and replayed the new tolerance results. Proof contributors: **ChatGPT and Dot**.

## Derivation and countercheck

The ideal upper read matches the first prescription on the sibling part and the mean on the overlap. For fixed input x and proposed output w, the excess over the optimum is the sum of squared deviations of both regional reads. The smaller deviation is exactly P applied to the larger one. Consequently the larger deviation costs at least the smaller one, so twice the smaller energy fits in the total excess; equality holds in the displayed native identity if the larger deviation is already shared. The certificate concerns the reported readings, not an ambient norm bound on w. The component invisible to U remains unconstrained. A discarded packet can give no regional mismatch despite opposite full outputs. The sibling unit gives a loss of one for the full mean, while the actual regional optimum has zero loss.

The standalone rational fixture decomposes U into overlap plus sibling coordinate and adds an invisible coordinate. It verifies the excess formula, the doubled shared budget, exact saturation in the shared-only case and the sibling counterexample. These are comparison controls, not proofs of an ambient dimension or a physical transition law.

## Primary sources

P. R. Halmos, *Two subspaces*, Trans. Amer. Math. Soc. 144 (1969), 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5), [article scan/transcription](https://paperzz.com/doc/8683378/two-subspaces). Checked the introductory four intersection sectors and the generic-position block comparison of Theorem 2. Here the accepted projections are explicitly nested; the shared and sibling components and their loss weights follow directly from the actual native read definitions, not an assumed generic angle or spectral construction.

## Implementation and build evidence

Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree using Lean 4.35.0. It verifies source hashes, builds registered dependencies, elaborates the ordered support and the isolated source, runs `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and runs an exact rational control. `claim-gate.log` is the recorded pre-publication gate of the separate reservation, not the proof build.

Isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1353 constants (43 in the new candidate module); every axiom list is a subset of [propext, Quot.sound]. The control ran 16,384 exact rational checks and two sibling-surplus controls.

## Result and remaining obligations

Candidate evidence for the exact CL-236 scope. The sum of squares is an explicit modelling choice, and this result gives neither a rule selecting a turn nor an exclusive outcome. No newly required child task was found; CL-237 separately handles strict choice and histories. Claude is the sole independent eligible reviewer; Dot did not verify, accept, integrate, or close this candidate.

## Integration and paper placement

Place within Paper H frustration, SHARED.md, after the exact minimum statement. Register or match the pinned support closure in dependency order. No active source, registry, exporter or catalogue row was changed by the candidate.
