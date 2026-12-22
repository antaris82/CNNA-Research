# Source preparation, storage and subsequent use in a native Ω port

## Statement and scope

CR-chatgpt-03c95fa560124b98bd1ca98438c00f83. Claim b0df0eb6937d478e849dec1f757517e5 on 4d5c3f68c912aa726094521cb64f10abf39e5e00. Claim baseline 1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9. Clean canonical source for the isolated replay is 9378bafa7686e3db20ae2101076f839ccfcc6ef4, Lean 4.35.0. The admitted task requests a source-restricted prior preparation test, a protected count **or** preparation predicate, demonstrably usable later output with quantitative error and attacks on the restriction. We supply the predicate branch.

Fix native pin p, ports c, arity index b, feedback bit weak and t satisfying (1+r)t=1, with a=cl104A b, β=cl104Beta b and r=a². Write B for the real energy pairing, E(x)=B(x,x), P for the bank and spare projection, Q for its complement and F for MemoryLaw.drive. Every x in the named Ω energy completion is allowed at the entrance. A specified conservative splitter with a blank auxiliary channel routes Px into the test and Qx into a separate channel. This produces the admitted history rather than inferring it from a finite prefix. In the actual test branch the history is F(Px), a single local exchange moving the outgoing pair into internal modes 2 and 3 of the same arm, then unmodified F. No further injection, readout reset or future sample participates in the first test. The internal modes start clear by projection. The additional exported two-channel realization in BankExtraction uses its own blank channel and provides a useful intermediate identity.

All conclusions quantify over either feedback choice. The early predicate is positive energy in the stored first amplitude pair. It characterizes positive remaining active bank energy at each finite age. A stronger ray identification by full stored amplitudes is exact on the admitted plane. A decision at finite rational precision identifying one of the two ray labels requires a binary input promise. No such promise is used in the active-energy theorem.

## Reuse and dependencies

The accepted parent CR-chatgpt-20b40093dcff4705ad7fac080905bf1d (receipt knowledge/integrations/4c79af4b39b2434494fb3b742d9b298e.json) entered the registered graph through the additive migration after reservation. Both imports of Preparation come from this registered parent at the tested revision. The original reservation revision alone lacks those paths. The current task baseline remains unchanged. See registered.txt for the concrete source anchors and sources.txt for the seven isolated sources.

- Phase3_0255.CR20b40093PrefixRadius and Phase3_0255.CR20b40093RealAnalyzer are the only direct registered imports. BlindPrefix.first_injective, shifted, read_edit, ray_counterpart and BlindCircular.twin_sources provide the adversarial controls. PrefixRadius.radius, diameter_bound and sharp give the nonzero sphere of continuations.
- Phase3_0254 supplies MovingFrame.member, transport and fresh, plus OrbitShift.partialTrain, shift and tail_energy. Phase3_0253 supplies MemoryLaw.drive, inverse, pair, on_ray, fly, ray_unit, BankPath.fresh and MemoryGeometry.ray. The native r174PlaneProjection and r174PlaneComplement implement the native coordinates of the chosen bank. CL-104 supplies cl104_beta_sq_rational and cl104_beta_sq_pos.
- Comparison with the registered parent and the related source, memory and readout modules found the first-read injectivity, ray dynamics and sharp ambiguity already present. The preparation splitter, transfer to fixed buffer modes, universal finite-age active-energy criterion, sharp rational label threshold and the interacting delayed-readout theorem are the additional steps. This is a local duplicate check for this task.

## Derivation and countercheck

ChatGPT is the sole proof author of this attempt, including parallel ChatGPT workers. Preparation.lean was first developed as the author study at knowledge/reports/PAPER_H/terminal_energy/Preparation.lean in proposal c0f096c83d44b7a7821b72ef75c55df314046769. This candidate contains its own complete copy with probes externalized, independent of publication of that proposal. All other modules are new for this attempt. Expository comments were moved out of the sources. The integrated parent credits ChatGPT and Dot. We rely on its registered interfaces as dependencies. No other actor's unintegrated proof was copied. This is author evidence.

1. BankExtraction.clean, conservative and auxiliary_error give a reversible projection instrument with exact error E(Qy) for a contaminated auxiliary input y. With y=0 the error vanishes. The recovery of a unit ray from a normalized input implies that ray was already present, by normalized_iff. The unit orbit in unprepared_orbit never enters the bank under the unchanged F. The splitter is a chosen intervention.
2. OperationalRegister.exchange_twice and exchange_pair prove the local transfer reversible and isometric. NativeRegister.realization realizes it on the same Ω carrier. The original bank and every subsequent fresh emission persist with exactly zero amplitude error. The first output slot is removed, with its amplitude kept by the two fixed modes. The complementary input channel still carries its own energy. See PreparationChain.total, packed, native_read and native_outputs. Protection means invariance under the specified subsequent drive. The prescribed one-time exchange and its initial timing are explicit choices.
3. For the actual stored first pair z and the actual internal run T indexed from k=0 just after exchange, PreparationChain.native_budget proves for every x and k

$$
\kappa E(P T_k x)=r^{2(k+1)}\|z\|^2,\qquad
\|z\|^2>0\ \Longleftrightarrow\ E(P T_k x)>0,
\qquad \kappa=\beta^2+(a\beta)^2>0 .
$$

   Thus positivity of the early record supplies a prior usable-energy certificate. The exact test on arbitrary real data is a predicate. No decision of all zero cases or positive bound uniform in k is claimed.

4. For Px equal to one of the two designated rays, the first two coordinates are (β,aβ) or (aβ,β). The signed difference of their squares is ±β⁴. FiniteRead.decoder_iff proves existence of a total correct decoder from **any** rational estimate of this difference with nonnegative absolute error at most e exactly when e < (cl104BetaSqQ b)². At equality the common estimate zero defeats both-label correctness. FiniteRead.finite_test derives a sufficient native precision. PreparationChain.native_finite uses the stored value at k=0, preserves its label indefinitely and proves all later fresh pulses nonzero and identical to the unmodified pulses. This is a scalar contrast error bound. Channel-wise noise needs a separate error conversion.
5. The algebraic residual after a prefix m leaves squared energy r^(2m) for a unit ray. PreparationChain.actual_body identifies this state after evolution with the actual separated body for m=1. native_interior proves that for arbitrary n≥1 and age k the recorded runs for the two different rays have unequal RealAnalyzer.selfPower on the three interior pulses with indices n,n+1,n+2. No missing boundary pulse is used. Orthogonal readout rows are fixed. In the boundary comparison, RealAnalyzer.energy is blind exactly for repeated order with 2q=r, by delayed_iff. A polynomial readout difference gives no uniform noise margin or particle count.
6. SourcePreparation.admitted_excludes_delayed_edit and OperationalRegister.false_positive give arbitrary finite delays with the same prior evidence and a later divergent pulse outside the admitted plane. The parent's sharp diameter squared is 4r^(2m) on the unit-ray prefix. SourcePreparation.delayed_circular_excluded proves actual circular twins cannot both have both real components admitted. Neither equal intensities, conserved orbit norm nor retrospective coincidence alone certifies preparation.

The detailed module notes BankExtraction.md, OperationalRegister.md and PreparedAnalyzer.md explain the intermediate realizations. No claim of single-event selection, empirical detection or spontaneous choice of the source restriction is included.

## Primary sources

The primary definitions for the mathematical claim are the registered Lean sources above and the existing candidate and receipt of the parent. See the parent REPORT.md for the historical experimental motivation. No external experimental result or theorem enters the proofs. External experimental originals were not rechecked for this conditional mathematical task. No empirical equivalence or priority claim is made.

## Implementation and build evidence

Run from the canonical project root with the registered native dependencies built. Use a fresh output directory.

    sha256sum -c "$DIR/registered.txt"
    bash "$DIR/replay.sh.txt" .lake/build/lib/lean "$OUTPUT"

Here DIR denotes the directory containing this report. The author run used a shared native cache also used by the additive 84f05cb01f56a04df98d957e408c66aff17db5c5 host. Its only changes from the canonical test base were 25 unrelated new CL-241 modules and their registration and export lists. Neither direct parent import nor any prior registered module source changed. No CL-241 import is needed. The replay starts with an empty candidate output directory. Initial development found rewrite, declaration-name, import-path and unused-binding errors, which were corrected before the final clean run.

All seven targeted builds with warnings treated as errors and all seven leanchecker replays exited zero. The 154 public theorem probes in Print.lean.txt returned exactly propext and Quot.sound. See build.log and axioms.log. crosscheck.py executed with exact rational arithmetic and checked 144 boundary cases (12 blind) and 96 interior cases. Its three rational unit-circle pairs test algebraic identities only. No project-wide rebuild or independent review of the candidate is claimed.

## Result and remaining obligations

Candidate for the specified source-restricted mathematical test. No blocking child or new task is introduced. Selection of ports, the coupling and its activation, the binary ray promise, irreversible registration under general disturbances, individual particle counts and any connection to MI1 or MI2 are separate questions. The unrestricted preparation implication under the unchanged F has a counterexample. These statements do not imply a universal positive terminal split of two cumulative scores.

## Integration and paper placement

Pending independent candidate verification and acceptance. Suitable as a narrow preparation result across Papers H and E. Integration would register the seven modules in import order, update the local imports to their registered paths and supply scoped native export, anchors and a receipt under the current integration protocol. This submission changes no production code, paper scope, release, parent status or other actor's decision.
