## Statement and scope

CL-216, claim 08b021c63d564728a3514d72c9fe085c. Source baseline 6c6035b21e612222c6e883b9cae33ca4f11420ca; isolated replay on its event-only child c25d5dd69254eb08d8f4bf56546895adee1ab2c4. Work on one named Ω energy completion and its actual dense core of finite rational gradient packets. Each model specifies a whole output vector for each embedded input and provides output representatives and an explicit packet cover. The cross-view squared-distance condition is necessary and sufficient for a unique nonexpansive extension. The equal-input obstruction and initial-state error control are included. The new comparison is between two different admissible prescriptions on the same core: a uniform output discrepancy in the energy norm persists with the same bound on the completion, and finite iterates accumulate at most the sum of step defects. A constant bound δ therefore contributes at most nδ after n steps. No convergence as n tends to infinity is asserted for a fixed positive δ.

## Reuse and dependencies

CompletionDynamicsDraft.lean is ChatGPT's unsealed draft copied byte-for-byte from Paper H at the pinned baseline (SHA-256 f79912c3486c5e819a351162fe668648a46ce5c6a1387ffbd0e5c79fffd3b51f). It is included unchanged solely to replay the exact source alongside the new OutputStability.lean. Reuse its sample_error, extend_exact, extend_stable, run and regional_extension_iff. ConsolidatedR89.MetricConvergenceJBridge supplies the dyadic square-to-norm threshold; R87 supplies the triangle inequality and symmetry of the same named energy metric. The existing run_uniform_error and response_uniform_error prove stability of the initial sample under the same operator. They do not compare two different output prescriptions. CL-215 treats compatible projected laws instead, with no supplied complete output at every regional input.

## Derivation and countercheck

At any named input choose the finite packet with squared tolerance at dyadic scale 2(k+1), giving norm tolerance at scale k+1. Compare both maps at that same packet. Nonexpansiveness controls the two approximation terms, and they add to the tolerance at scale k. Since this works for each precision, the original pointwise discrepancy bound holds globally. Induct on the actual unary step count; the next error is at most the previous discrepancy plus the current step defect evaluated along the second trajectory. A bounded sum gives uniform orbital comparison, and a constant defect gives the linear norm bound. The two regional families each must satisfy their own cross-distance condition; proximity between their outputs cannot replace that condition.

For sharpness on this same carrier, compare identity with translation by any fixed vector v. Translation is an isometry of distances, not an assertion of a norm-preserving primitive response. At every input its squared one-step discrepancy from identity is E(v). From zero the squared orbit discrepancy is exactly n² E(v). Thus a time-uniform stability bound for a changed rule cannot be inferred merely from nonexpansiveness and a fixed small one-step error. The old uniform estimate remains valid when only the initial preparation is changed.

## Primary sources

Project Paper H, Local/global dynamics, COMPLETION.md at https://github.com/antaris82/CNNA-Research/blob/6c6035b21e612222c6e883b9cae33ca4f11420ca/knowledge/reports/PAPER_H/local_global/COMPLETION.md . Compare A. M. Ostrowski, The Round-off Stability of Iterations, ZAMM 47 (1967), 77–81, DOI 10.1002/zamm.19670470202, publisher abstract checked. Its convergence-under-perturbation question has additional convergence assumptions; the present native finite bound and exact drift example are not an application of his theorem.

## Implementation and build evidence

Both Lean files are unregistered. Lean 4.35.0; isolated targeted Lake dependency build (888 jobs, cached artifacts permitted); the adopted source compiled to an isolated temporary module, then OutputStability.lean and a temporary probe all exited zero without warnings. The logs probe all 20 adopted proof endpoints and 11 new proof endpoints. All are within propext and Quot.sound. No native_decide, sorry, admit, Classical or new axiom. Full project build and independent verification were not claimed.

## Result and remaining obligations

Resolved at candidate level within the registered conditional scope: existence, uniqueness, cross-view necessity, explicit finite-gradient coverage and uniform initial-state iteration error. The new estimates cover perturbations of the rule and show the linear budget is sharp without more hypotheses. Nothing here identifies distinct clocks, proves physical convergence, or turns a projected read into full-vector data. These are existing subjects of CL-209, CL-215 and CL-217–220; no new duplicate follow-up.

## Integration and paper placement

Paper H, local/global supplement, dense full-output extension route. If independently approved, retain the separation from compatible projected laws and from sampling changes. No active module, Lake registration or canonical catalogue table was changed.
