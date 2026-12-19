## Statement and scope

CL-209, claim ff8cb24534734e60b458dfff660ef287. Source 1eecb8a096e61142fcbae9fb8563f19b1dc66732; isolated reservation bccee3c0a7e6252bfff920898c9112b736142a40, tree 918350ec022e5a839cb06e946964201ef15af390. Let a source enclosure and an intended target enclosure be disjoint actual Ω sectors on the completed Haar energy carrier. If every cut in a primitive reflection word is nested with or disjoint from the source enclosure, the word commutes with the source projection and preserves the energy in that enclosure. The output of a unit source vector is orthogonal to every target vector; its distance from any unit target is exactly the square root of two. Exact cross-enclosure transfer requires a word not made entirely of nested or disjoint cuts relative to the source, and likewise relative to the target.

## Reuse and dependencies

The proof composes existing native nested and disjoint projection laws (G556 and G558), reflection and energy laws (G563), and the word evaluator. It reuses ChordDriverIsometry.word_preserves_pair and separation_on_units, and the metric of ConsolidatedR87.MetricComplexRoot. ParallelClockWord already handled prescribed double-response blocks; the new endpoints cover arbitrary finite interleavings of individual reflections, cuts both above and below the source enclosure, and a signed unit-target error. The stock exterior routing plan already implements controlled one-vector binary mode hops and must not be confused with the present obstruction: its usable words need not stay in the commuting class. It does not by itself establish the two-dimensional arity-five cyclic router.

## Derivation and countercheck

Nested projections compose to the smaller projection in both orders; disjoint projections compose to zero in both orders. Since a reflection is twice its sector projection minus the identity, it commutes with the enclosure projection in both cases. Fold this identity over the actual primitive letters. Exact transfer and every approximation with norm error below the square root of two are excluded in this class, because their signed squared distance is exactly two, independently of length. Applying the same energy invariant to the destination shows why a word commuting there also cannot achieve exact routing. These are native theorems; no assertion says that every non-nested overlapping cut suffices. As a separate arithmetic control, a rational two-axis toy verifies the obstruction and shows how a noncommuting reflection can transfer a unit axis exactly in an abstract model. The toy is not a native Ω cut construction.

## Primary sources

Project primary sources: [the signed history candidate](https://github.com/antaris82/CNNA-Research/commit/1eecb8a096e61142fcbae9fb8563f19b1dc66732), [G563 Haar reflection](https://github.com/antaris82/CNNA-Research/blob/1eecb8a096e61142fcbae9fb8563f19b1dc66732/Interfaces/LocalGlobalBridge/Rootless_Global/G563HaarSectorReflection.lean), and [ExteriorRoutingPlan](https://github.com/antaris82/CNNA-Research/blob/1eecb8a096e61142fcbae9fb8563f19b1dc66732/PHASE_III/Phase3_0154/ExteriorRoutingPlan.lean). The finite proof is by commutation, orthogonality and energy polarization; it requires no comparison theorem from another model.

## Implementation and build evidence

ChordEnclosureRouting.lean: aligned_projection, word_commutes_enclosure, enclosed_energy_same, no_disjoint_read, no_route_squared_distance, no_route_exact_distance, routing_requires_boundary_cut and routing_requires_target_boundary. replay.txt checks source hashes, compiles pinned native dependencies and the isolated candidate, runs leanchecker, performs a temporary all-constant axiom scan, and runs an exact arithmetic control. See build.log, axioms.log, control.log and claim-gate.log.

## Result and remaining obligations

Partial CL-209. A cyclic routing strategy across separate enclosures cannot use only cuts commuting by nesting or disjointness. Whether an actual overlap can transfer both chart basis directions together, with controlled influence on other enclosures and the correct cumulative arity-five word, remains open. This bound does not apply to a wholly different encoding within one enclosure, nor do we claim that the 176-dimensional history requires separate enclosures. No new child is needed: primitive realization is already part of CL-209.

## Integration and paper placement

Paper H, beside the 176-dimensional linear comparison. Keep the optional routing architecture separate from the rank lower bound and from physical time.
