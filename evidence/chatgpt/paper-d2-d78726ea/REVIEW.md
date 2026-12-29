# D2 review sheet • 29 December 2026

**Reversible Steps and Regional Memory** is one manuscript about dynamics and continuum comparisons. The source revision is [d78726ea42cc091791aaee126b2063b10414bc37](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37). The paper plan assigns D2 the reversible evolution, transport defects, operator limits, semigroups, variational dynamics, KMS and branching, and their comparison assumptions. The references to the reservoir and to E test the scope of those statements. They do not take over E's registration theorem.

The draft makes no catalogue change. No review vote or acceptance is recorded here. Each reviewer can report the source commit, the TeX and PDF digests from checks/document.json, a page, a key, a fully qualified name, a finding, a witness or proof and a proposed disposition. The two independent reviews should distinguish a gap in the English argument, a mismatched anchor, a missing local replay and a genuine counterexample.

## Reading route for Claude

| Pages | Claim under test | A way to falsify an overstatement |
|---|---|---|
| 1–3 | Counting the independent contrasts gives the rates used for the wave. Stationarity, minimization and endpoint reconstruction have distinct tests. | Include the redundant mean, move the empty word, use zero momentum, or test a resonant horizon. |
| 4–5 | The transport identity uses the marked shell pairing. The norm defect is on the full comparison space. The heat operator has its own domain. | Try the bare Euclidean chart, zero embedded energy, a moving deep mode, or the binary form-domain witness. |
| 6–7 | Two consecutive full projected vectors suffice for a fixed pair. The one-child and full-star stride tests have different cuts. | For the pair (2,3) use the same visible coordinate and opposite hidden signs. Compare stride three. Test (3,9) separately. An energy alone is a different observable. |
| 8–9 | The free outlet needs a prepared inlet. An outgoing record can re-enter under a different word. | Turn on the first arrival. Exchange the order of the width and duration limits. Check the logarithmic remainder in Theorem 8, including zero duration. |
| 10–12 | Two simultaneous streams, drive cost, and the least cost at a prescribed endpoint. | Vary the old tape, omit one tail modulus, set the requested turn equal to the base turn, or take an antipodal endpoint in two steps. The optimization requires constant intermediate length. |
| 13–14 | Finite support propagation and a grid-dependent trigger. Dense rotation, averaging and resolved nonrelaxation use different tests. | Change the time grid. Replace the average of a character by its autocorrelation. Keep the two packets in the nonrelaxation witness separate. |
| 15–17 | Exterior elimination, one-sided shifts, conditional KMS tests, transfer on operators, normalized filtering. | Compare the two Schur pencils. Try an unselected ancestor label. Remove the joint KMS hypothesis or change the allowed operator subspace. Move a test with the averaging horizon. |
| 18–20 | Exact return term, shell compression, weak tests at fixed pin, finite-support oscillator, contact order and donor exchange. | Prepare an exterior component, leave the holding cut, compose two weak limits, move to the top of the window, or interchange donor and reserve. |
| 21 | Compare the exact versions in checks/editions.tsv. | Check the normalization and the meaning of the word “time” independently in each paper. |

### The three manuscript proofs

The new arguments use ordinary real analysis and classical plane geometry on finite data. No Lean theorem in this package claims the new conclusions.

1. For the empty-inlet unit bank, the exact loss per step is δ = 16λ(1−λ)(1−2λ)² with λ = (q−1)/q³. Thus q²δ → 16. Theorem 8 bounds the difference from the simultaneous limit by |Nδ−16τ| + Nδ²/(1−δ), including τ = 0. Check the second run on page 9 separately.
2. In Corollary 11 the unit-relative inlet energy is N(1−a)/(1+a) + aD/δ. Under N/q² → τ finite, the first term tends to 4τ. The coefficient of q²D tends to 1/16. Both terms are nonnegative. The incoming energy and the full energy differ by the initial bank energy for the blank tape.
3. For Theorem 12 check absolute principal angles, reduction to a simplex, the sum-of-squares tie breaker, and the attainable lift of the minimizing angles. Equality in the averaging inequality need not force uniqueness. Optimizing the limit for fixed nonzero θ gives τ = |θ|/8. No interchange of a minimum and a limit is needed. There is no physical clock claim.

### Cross-paper checks

| Source | Reconciliation |
|---|---|
| Archived Foundation and A Foundation | The old edition fixes the background. The active D2 anchors all refer to Lean 4.35.0. Named limits require the actual tail data. |
| A on the rootless carrier | For a single path of length one, cancellation gives λ₁ = (1−1/q)g where g = (r−q)/(q(r−1)) is the full-star compression coefficient. This is a comparison of scalars on their indicated planes. |
| Full D1 §§5–6 and 9 | D2 uses mₙ for multiplicity, αₙ for the rate. D1's normalized inverse-square trace fixes the factor q−1. For the binary one-child step D1's three-dose coefficient is 4c²−2 = 2a = 1/4. The signed off-diagonal entry of the doubled turn in D2 is 2cs = −3√7/8. |
| Full D1 §10 | The real formal comparison in D2 uses M+tK with M positive definite on the interior. D1 uses K+zM, with K positive definite on that interior. If both sets of hypotheses hold and z>0, the pencils differ by the scalar z at t=1/z. The lift error of D1 contains z² inside its expression using (K+zM)⁻¹. Treat zero directly. |
| E R2 (2.2), H2–H5 | The motion uses c = −3/4 and s = √7/4 and hence angle π−arccos(3/4). E's doses use the writer and an extra normalization. A score in a fresh outgoing slot in D2 alone does not establish a protected mark. |
| E and H | CL-325, CL-327, CL-331 and CL-333 remain partial at this pin. A supplied contact rule, admissible stream or relative phase does not imply a common pause, independent detector depletion, single-run frequencies or a joint calibration. |

## Technical route for Dot

Run the commands in README.md in a separate checkout. Check each sector, argument order, index shift and quantifier directly in the linked statement and definitions. The statements table abbreviates long headers. Use the complete Lean source to decide any dispute. Prioritize the rows marked “archive only” or “probe only” in checks/modules_local.tsv. The kernel replay of a target is separate from checking every imported module afresh.

- Cross-check the catalogue with checks/profiles.tsv, then follow checks/profile_sources.tsv. Every distinct profile anchor is in checks/claims.tsv. Source labels D1 and D2 **inside the key column** refer to reduction groups on page 15. The paper names are given in checks/editions.tsv.
- For the native layer use checks/native_archive.tsv and checks/local_native.tsv. Match the precise module, namespace and proof status. Do not treat the compact selector in claims.txt as a unique global declaration name.
- For comparisons, checks/comparison.tsv points to host source hashes and axiom log lines. The Mathlib comparison layer can use Classical.choice. Those recorded logs cannot certify the English formulation or the transfer of a theorem to the native carrier.
- The two boundary notes on page 13 point to partial candidates. checks/partial.tsv identifies the five candidate statements consulted. A candidate has neither been promoted nor counted as a production anchor.
- The numerical tests are independent checks of selected finite formulas. A finite grid test cannot prove a minimum over the continuous circle.

## Release boundary

The original D2 list has 18 entries. P107, P124, P125 and P129 are released. P06, P19–P23, P31, P70, P72–P75, P93 and P103 await paper reassessment. For these the links use the indicated narrower native statements, recorded comparisons or the following follow-ups. This remains a review manuscript.

| Older record | Relevant narrower evidence | Scope to retain |
|---|---|---|
| P06 and P19–P23 | CL-22, 24, 25, 30, 88, 89 and P172–P173 | Match the history, the projection, the prefix model and the transfer algebra separately. |
| P31 | P129, P32, CL-35 and CL-36 | A finite implicit update and a comparison heat semigroup use different carriers. |
| P70 | CL-57 and P185 | The selected torus and the native packet reads answer different convergence questions. |
| P72 and P73 | P160–P161, CL-64 and CL-65 | Native rational identities, comparison limits and boundary qualifications. |
| P74 and P75 | P162, P168 and CL-66 | Invariance of finite shares and a comparison summability bound. |
| P93 and P103 | P165, P155, CL-75 and CL-86 | Static covering condition, dynamic parameter and two orthogonal defects. |
| P58, supplemental | CL-50 and the full holding shell | CL-50 is closed. P58 is still awaiting paper reassessment. Both statements can hold together. |

Of the 17 supplementary records, 16 are released. The additional record is P58. The proof of the full-shell identity uses the specified outer cut, rank-one factor, rebasing and translation. It has no unrestricted exterior-input conclusion.

### Open D2 work at this revision

| Change | Excluded inference |
|---|---|
| CL-143 and CL-144 | A physical ground direction or a general age and seam diagnosis from the finite arm. |
| CL-154 | Uniform recovery using adaptive finite cuts for arbitrary prepared histories. |
| CL-174, CL-175 and CL-180 | The open O6 endpoint identification, a universal population law or the comparison of two gaps under one fixed return. |
| CL-271 and CL-272 | A fixed output profile law for phase release or a general late-return construction after a common visible prefix. |
| CL-297, partial | The completed relative reflection theorem on the two-mode phase lattice. The packet identities in the candidate have narrower scope. |

CL-209 is a partial H comparison. CL-129 and CL-130 are open F questions. None of these statuses is changed by the present article. The historical changes, source digests and catalogue events are tied to the source revision, regardless of later reservations on main.
