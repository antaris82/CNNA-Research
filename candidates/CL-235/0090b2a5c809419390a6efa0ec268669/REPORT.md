## Statement and scope

CL-235, Paper H, Lean 4.35.0. Reservation `6a4bbe42266ba5a20f27903056cd0dcef2b78d36` (parent `32064f979ea084d8b19dd7d5fb00323307dca7d9`). Verify the exact squared-energy identity, optimal common tolerance and unique optimal read for two prescribed native Ω Response outputs on a common completed carrier. Replay both equal-energy unit probes for the total and projected conflicts. New: if both output errors are within the optimal squared tolerance plus e, the squared distance to the unique midpoint is at most e. The mean-loss sublevel criterion is an exact equivalence. There are separate native results for the full energy carrier and the shared read.

## Reuse and dependencies

The pinned draft closure is in `support.tsv`. `LocalStar.Rootless.ConflictCost.gap`, `.feasible`, `.unique_fit`, `.minimax`, and `.shared_minimax` supply the variance identity and sharp optimum. `.stable_unit`, `.frustrated_unit`, and `.shared_units` compare the actual units in both sectors. The former has zero conflict and the latter has unit conflict; equal energy alone determines neither. The original `ConflictCostDraft.lean` was produced in the ChatGPT Paper H workstream and entered at [48d61d2](https://github.com/antaris82/CNNA-Research/commit/48d61d2d044844c3ef486887dac4d04d940f2f2e). Dot developed the new tolerance results below and produced this isolated candidate and replay. Proof contributors: **ChatGPT and Dot**. No previous candidate is overwritten. CL-209 has a different approximation-budget obstruction, and CL-236 treats the specific regional requests; this additional bound concerns movement of the fitted output around the exact minimax point.

## Derivation and countercheck

At fixed preparation x write the targets as a and b. Let the midpoint be m and the optimal common squared tolerance be q*. The existing identity expresses the arithmetic mean of the two squared errors as q* plus the squared distance from the proposed output to m. If each error is at most q*+e, their mean is also; cancelling q* gives the desired bound. Conversely the mean-loss condition is equivalent to the radius condition, without requiring that each individual error be small. For the common fit, only the stated implication is used. The shared-read bound applies the same argument to the projected pair, not to an arbitrary unseen ambient component. The stable native unit and a zero proposed output attain the bound when e=1, so a smaller universal coefficient is impossible even on the actual named carrier. Rational controls also reproduce equality in an orthogonal displacement with unequal targets; this extra saturation fixture is not asserted as an Ω embedding.

## Primary sources

S. Bravyi and B. Terhal, *Complexity of stoquastic frustration-free Hamiltonians*, SIAM J. Comput. 39 (2009), 1462 ff., [arXiv:0806.1746](https://arxiv.org/abs/0806.1746). Checked the original abstract's definition in terms of a common ground state for each term. CNNA here has two prescribed Response outputs and squared errors, not Hamiltonian terms; the shared feature is simultaneous satisfaction. No complexity, Hamiltonian, or stochastic assumption is imported.

## Implementation and build evidence

Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree using Lean 4.35.0. It verifies source hashes, builds registered dependencies, elaborates the ordered support and the isolated source, runs `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and runs an exact rational control. `claim-gate.log` is the recorded pre-publication gate of the separate reservation, not the proof build.

Isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1142 constants (33 in the new candidate module); every axiom list is a subset of [propext, Quot.sound]. The control ran 31,250 exact rational checks and five sharp orthogonal slack fixtures.

## Result and remaining obligations

Candidate evidence for the exact CL-235 scope. The common tolerance does not select a physical operation or preparation. A stable unit rules out a uniformly positive cost over all unit inputs. The unique optimum and stability concern one pair and one specified carrier/read, not covariance, a time law or an exclusive outcome. No new required child obligation was found. Claude is the sole independent eligible reviewer under the active provenance rules; no review, acceptance, integration or closure was performed by Dot.

## Integration and paper placement

Place within Paper H frustration, COST.md, after the common-tolerance result and before the structural regional and choice studies. Register or match the pinned support closure in dependency order. No active source, registry, exporter or catalogue row was changed by the candidate.
