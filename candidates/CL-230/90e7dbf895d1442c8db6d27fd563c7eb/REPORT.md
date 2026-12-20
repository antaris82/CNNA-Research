## Statement and scope

CL-230, Paper H, reservation `0c4e68343226fd4d96e4ff1490d104a30007e7dc` (parent `4913188627df0e1b95ff954f2fa77d11299c7278`), Lean 4.35.0. On one actual named real Ω energy completion and arbitrary pin, verify that pairing-preserving maps close on fixed edges lift to fixed completed inputs via finite edge packets. Replay the Boolean sign action, the strong-limit criterion for a supplied mask, and involutivity of any attained strong limit without a global choice of row values. New: the squared energy distance between two sign-mask outputs on x equals four times the energy of the projection of x onto precisely the rows on which those masks differ. This gives a native exact budget test and a strong-limit criterion in terms of actual disagreement energy for every fixed input.

## Reuse and dependencies

The exact draft closure is pinned and ordered in `support.tsv`. `LocalStar.Rootless.EdgeLift.from_edges`, `.finite_family`, `.covered_family`, and `.moving_input` preserve the stated threshold quantifiers; they do not give operator-norm control. `LocalStar.Rootless.SignMask.coord`, `.combine`, `.pair` and `.square` provide the actual global sign operators. `LocalStar.Rootless.MaskLimit.exact`, `.criterion` and `.involutive` give the choice-free limit claims. The new `MaskDisagreementEnergy` reuses `p3cm_edge_mask_coord`, `r164EdgeCoord_ext` and native energy scaling. The inventory revealed finite sign-geometry formulas, and CL-229 checks a worst-case star-versus-mask gap; neither is the exact disagreement-energy formula for two arbitrary row sign masks on this completed carrier.

## Derivation and countercheck

In each oriented-edge coordinate, x−flip(f)x is zero if f does not mark its row, and twice its input coordinate otherwise. The existing named edge mask gives this projection on the full carrier, so extensionality identifies the actual vectors. Applying the same pairing-preserving flip(f) to both outputs replaces the pair by x and flip(f XOR g)x. Native energy scaling gives exactly 4 Energy(projected x), with no choice, finite-dimensional approximation, or unproved exchange of sums. The scalar factor shifts the native dyadic energy budget by exactly two precision steps. For a supplied target mask, strong convergence is equivalent to the disagreement energy tending to zero for every fixed input. This also explains why disagreement can persist on arbitrarily late rows while the effect on each fixed completed input goes to zero. The result does not supply a target mask where none has been named.

The exact rational weighted-coordinate checks validate involution, energy preservation, XOR and the disagreement formula independently. A geometric fixed energy profile and a moving unit demonstrate different tails for the same sequence of single-row changes. These are comparison controls, not proofs of the completed Ω identities.

## Primary sources

S. Banach and H. Steinhaus, *Sur le principe de la condensation de singularités*, Fundamenta Mathematicae 9 (1927), 50–61, [original article reprint](https://kielich.amu.edu.pl/Stefan_Banach/pdf/oeuvres2/366.pdf). Checked Lemma 3 (reprint p. 368) on pointwise bounded families giving a uniform norm bound under the paper's hypotheses. The direction is different here: pairing preservation already supplies a uniform bound, and the proof transfers approximation from finite generators to each completed input by explicit estimates. It does not derive uniform convergence on a unit ball and does not use a Baire category theorem.

## Implementation and build evidence

`MaskDisagreementEnergy.lean` supplies the exact new endpoints. Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree with pinned Lean 4.35.0 on PATH. It hashes the support, builds the registered dependencies, elaborates the drafts and candidate in isolation, runs `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and runs the separate rational control. `claim-gate.log` is the recorded pre-publication gate of the distinct reservation, not the proof build.


The isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1225 constants, including 46 in the new module. Every axiom list is a subset of [propext, Quot.sound]. The raw rows are in axioms.log. The control recorded 139,264 exact finite comparisons plus 24 geometric profile checks.

## Result and remaining obligations

Candidate-ready for the exact CL-230 scope. The additional condition quantifies the error on fixed inputs and does not assert uniform convergence or a physical clock. The given-mask criterion and involutivity of an attained limit are logically different, and neither constructs a global mask by choice. No new required child obligation was found. Independent verification and integration are outstanding.

## Integration and paper placement

Attach to Paper H reactivation, LIFT.md and LIMIT.md, after the Boolean action and before applying the fixed-vector criterion to particular executions. Reuse the pinned native closure in dependency order, checking any previous registrations for exact declaration identity. No active source, registry, exporter or catalogue row was changed by the candidate.
