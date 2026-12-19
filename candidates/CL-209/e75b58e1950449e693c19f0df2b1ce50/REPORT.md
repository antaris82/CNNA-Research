## Statement and scope

CL-209, claim e75b58e1950449e693c19f0df2b1ce50. Source 3cacbb41f6347ead4350c335e9fab959751e421a; isolated reservation 17bc996446ca3aa7a32036dde0216c92b3cc3926 (tree 15eba616d4398ba9ececb2fdcb1acc9b2caa3161). On the existing completed Ω Response carrier, suppose the combined input is an additive superposition of driver state and data, and the same map produces the signed vector data output for both driver phases. For the actual arity-five unit data direction, the two scheduled target actions are one and two native four-reflection rounds. Any additive map, even without invertibility or a bound on the driver output, needs a uniform error of at least 44/125 in the existing Haar energy norm on the four inputs. In particular no fixed primitive word followed by a fixed additive readout can implement these four vector targets exactly.

## Reuse and dependencies

The earlier ChordDriverIsometry candidate ruled out a fixed isometry on two driver states by comparing driver outputs. This candidate imposes nothing on the driver output and constrains only the data. A stock search found Paper H RISE_WRITE and R240 / response-algebra linearity results. RISE_WRITE treats a different target and its protected component; it does not give the arity-five variable-count bound here. ChordFiveCycle and ChordDriverIsometry provide the native chord, unit chart, actual Response step, target pairing, and certified claims' support files. ConsolidatedR87.MetricComplexRoot supplies the completed Haar energy metric, triangle inequality, and pinned-state extensionality. PrimitiveWordEval and the generated response algebra supply the fixed-word reduction and additivity.

## Derivation and countercheck

For an additive map T and any driver state b, the data difference T(b+y)-T(b-y) is T(y)-T(-y), independent of b. Hence the two observed differences on the two signed pairs coincide. If each output has norm error at most e, the observed difference is within 2e of its prescribed difference on either pair. The two prescribed differences are 2u and 2v, with u=Vy and v=V²y on the actual unit direction y. Thus 2||u-v|| ≤ 4e. Because V is a unit chart rotation, ||Vy−V²y|| equals the one-round chord 88/125, giving e ≥ 44/125. This is kernel-checked on the actual energy space. The exact rational control checks the slot-zero / slot-87 counts on the already prescribed zigzag, and the midpoint. The relaxed class of additive data reads on the direct sum can attain the bound on these probes by ignoring the driver and taking the average of V and V² on the data plane. This last observation is analytic, not a primitive-word realization or a separate Lean theorem.

## Primary sources

Project primary source: [Paper H CLOCKS.md, §§1–2](https://github.com/antaris82/CNNA-Research/blob/3cacbb41f6347ead4350c335e9fab959751e421a/knowledge/reports/PAPER_H/CLOCKS.md). The prior finite [zigzag schedule](https://github.com/antaris82/CNNA-Research/commit/7a27d9146b071d261ba3184a55b1647484417343) specifies the disjoint blocks and uses the one and two data rounds at the first and last slots for start zero. The obstruction is elementary addition and the triangle inequality; it does not use a quantum programming theorem or assume a physical clock.

## Implementation and build evidence

ChordDataControl.lean. Main endpoints: signed_data_independent, signed_uniform_bound, target_distance, data_branches, data_signed_branches, actual_data_floor, actual_data_no_exact, word_read_add. replay.txt recompiles exact hashed support files and the isolated candidate with Lean 4.35.0, replays with leanchecker, enumerates every constant of the candidate in a temporary external axiom audit, and runs an exact-arithmetic control. See build.log, axioms.log, control.log and claim-gate.log. No active sources or workflow rules are changed.

## Result and remaining obligations

Partial CL-209: even a freely chosen fixed additive map and fixed additive data read cannot realize phase-controlled one/two-round signed data transport on the additive encoding. Allowing an unconstrained hidden driver output alone does not remove this obstruction. Nonseparable input encodings with driver–data correlations, a nonlinear read, state-dependent evolution, and an alternative phase-independent target are not excluded. An intrinsically selected program, covariant continuum limit and physical clock remain unproved within CL-209. No new proof obligation is split off because these are existing requirements or explicit scope exclusions.

## Integration and paper placement

Paper H, beside CLOCKS.md’s finite synchronization and the prescribed signed zigzag. Present the new data-only obstruction separately from the prior driver-isometry obstruction. The metric here is the completed Response energy norm, not a tree metric.
