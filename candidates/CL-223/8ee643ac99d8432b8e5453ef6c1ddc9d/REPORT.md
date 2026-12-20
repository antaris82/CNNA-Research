## Statement and scope

CL-223, claim 8ee643ac99d8432b8e5453ef6c1ddc9d. Source 1cbe08104293624f92eadb482cb939d07821bc2b; isolated reservation 855a40ad8ade1bfca4d70b0270e742f7a1a2ebea, tree 219d06460b8f1d7ee9c80fed3abb5d6e25c706cb. On the named real Ω energy carrier of the actual joined stars, let T and S be the two completed triples, with S transported to the first pin, and let Mx=(Tx+Sx)/2. The pinned mean development proves the weighted energy identity, a projection criterion with the displacement hypothesis T(Sx−x)=Sx−x, and the actual uniqueness of the common stable representative preserving all joint stable vector readings. The constructed probe y+z has energy two; M(y+z)=z with energy one.

The new theorem explicitly retains the two discarded channels: Ux=(x−Tx)/2 and Vx=(x−Sx)/2. The vectors Mx,Ux,Vx have joint signs (+,+), (−,+), (+,−), respectively; they are pairwise orthogonal and reconstruct x. Their three energies sum exactly to the initial energy. Each loss-channel map is idempotent and annihilates the image of the other. The (−,−) sector contains only zero. The actual discarded unit y is recovered exactly by U, with zero second loss, not destroyed. The proof does not claim both single-negative sectors have an exhibited nonzero vector, and it does not posit a law that runs this mean or stores the two channels.

## Reuse and dependencies

Replayed the pinned, previously unsealed MeanResponseDraft, MeanProjectionDraft and JoinedMeanDraft plus their native import closure (support.tsv). Key stock endpoints: LocalStar.Rootless.MeanResponse.budget/symmetric_budget/symmetric_recovery, MeanProjection.projection/projection_read/product_fixed/residual_budget, JoinedMean.actual/erased/retained/selected/energies/conserved_read/unique and SharedTicks.residual_fixed/competition. The latter is reported as CL-222 independently, but this package uses the byte-pinned source draft, not the unverified candidate. The earlier G566 parallelogram identity and the generic two-output mean/difference recovery do not yield the three actual joint sign channels without the displacement and commutation facts. A source and candidate search found no matching joint sign-split endpoint.

## Derivation and countercheck

For a self-adjoint involution its half-displacement is negated by that involution. In this pair T fixes the S displacement; commutation and adjointness give the swapped statement for S on the T displacement. Thus the two half-displacements are each sign-reversed only by their own triple. The exact half-sum identity cancels the Tx and Sx terms in Mx+Ux+Vx. Different signs for a self-adjoint word imply zero cross-pairing (a scalar equal to its negative is zero); pairwise orthogonality turns reconstruction into an energy sum. If both triples negate x, their product fixes x, and the proven fixed-space characterization then forces x to vanish. The finite Python fixture tests these identities on 125 exact rational vectors and separately checks that the commuting pair T=S=−I does not have an idempotent mean and violates the displacement premise. Neither control substitutes for the actual-carrier proof.

## Primary sources

Project primary sources on this revision: [MEAN](https://github.com/antaris82/CNNA-Research/blob/1cbe08104293624f92eadb482cb939d07821bc2b/knowledge/reports/PAPER_H/selection/MEAN.md), [FILTER](https://github.com/antaris82/CNNA-Research/blob/1cbe08104293624f92eadb482cb939d07821bc2b/knowledge/reports/PAPER_H/selection/FILTER.md) and [TICKS](https://github.com/antaris82/CNNA-Research/blob/1cbe08104293624f92eadb482cb939d07821bc2b/knowledge/reports/PAPER_H/selection/TICKS.md). P. R. Halmos, *Two Subspaces* (1969), Trans. AMS 144, 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5), Theorem 2 and its commutant discussion in the [original-paper text mirror](https://paperzz.com/doc/8683378/two-subspaces), give a classical two-projection comparison in generic position. That normal form does not establish this Ω pair's displacement premise, its exact stable representative or the exclusion of the joint negative channel. No classical spectral decomposition is used.

## Implementation and build evidence

JoinedSignSplit.lean: first_signs, second_signs, reconstruct, pairwise_orthogonal, energy_split, no_double_negative, loss_channels_separate and loss_carried. With Lean 4.35.0 on the reservation source, run bash replay.txt from the isolated checkout with the toolchain on PATH. It verifies all support hashes, builds the registered native dependencies, compiles the stock draft chain and candidate, replays the kernel with leanchecker, enumerates all constants (including private and generated auxiliaries) for the isolated modules, and runs an exact rational control. See build.log, axioms.log, control.log and claim-gate.log. The temporary axiom probe is not part of any production import path or registered audit.
Final isolated replay exit 0, zero warnings, 984 constants across 19 modules, including 59 in the new module. The first development run failed on the reversed displacement equality; the final module includes the explicit additive interchange proof, with no new premise.

## Result and remaining obligations

Candidate-ready for the scoped CL-223 checks. Independent replay and acceptance are still required. Orthogonal splitting of one completed pair does not establish that the components are physically local, that faster interleavings preserve them, or that a clock, irreversible outcome or measurement law follows. No new duplicate obligation is created.

## Integration and paper placement

Paper H, selection/MEAN.md, FILTER.md and TICKS.md. Preserve the displacement premise and same-carrier state pairing. Distinguish the intentionally discarded information of what M alone returns, the explicitly recoverable full set of channels, and any extra physical requirement to keep them available.
