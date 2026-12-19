## Statement and scope

CL-219, claim d7510de39c2b412d9a69c7a0018ccb2a. Source daf8dde3bea39ac4799dec2ea863b790f7b9fcdc; isolated reservation ad16ad7801a11a02c3160ad772c897a00d03c6b1, tree c0dbe3b2e8031eaf37c6ed74ee3f5eaeaf826812. For an actual Ω parent sector with arity q and the finite sum of its q admitted child sectors at arity m>q, denote the selected two-reflection turn by W and the parent projection by D. At a positive stride r, the full parent output DW^r x is a function of Dx alone for all completed states x if and only if (q,m) is (2,3) or (3,9) and r is a multiple of three. No linearity assumption is imposed on the proposed regional function, and r=0 is outside the classification.

## Reuse and dependencies

The nine existing unsealed Lean sources in Paper H/local_global already contain the constituent proofs; this candidate does not claim their discovery or duplicate them. support.tsv binds the exact copies to the reserved source. The added wrapper composes the prior gain classification with the arity enumeration using actual arities (not the internal indices), and identifies the explicit canonical update directly. No earlier sealed CL-219 package or integrated endpoint with this complete classification was found.

## Derivation and countercheck

StarCompressionDraft proves the full finite admitted child sum and its scalar gain on visible contrasts, including the native hidden directions and their transfers. CrossingSpanDraft proves that the range of the invisible contribution under DE is exactly the visible contrast span, including a constructive preimage and a kernel characterization. StarStrideDraft and ExactStrideDraft expose the signed hidden-input test; away from resonance the exact denominator argument makes it nonzero at every positive stride. At the resonant gain 1/4, one marked hidden response cycles with period three, but sufficiency is not inferred from that witness: StarResonanceDraft controls the whole hidden subspace and proves that every third parent read factors. StarSamplingDraft proves necessity and sufficiency, and enumerates (2,3) and (3,9). The added canonical_read_iff proves that a factorization can be taken to be the restriction of the prescribed orbit itself, since the parent read is idempotent. Exact rational coordinate controls independently test the gain and sampled matrix entries; they do not prove the full-carrier result.

## Primary sources

Project primary sources: [finite star](https://github.com/antaris82/CNNA-Research/blob/daf8dde3bea39ac4799dec2ea863b790f7b9fcdc/knowledge/reports/PAPER_H/local_global/STAR.md), [crossing span](https://github.com/antaris82/CNNA-Research/blob/daf8dde3bea39ac4799dec2ea863b790f7b9fcdc/knowledge/reports/PAPER_H/local_global/SPAN.md), and [positive-stride classification](https://github.com/antaris82/CNNA-Research/blob/daf8dde3bea39ac4799dec2ea863b790f7b9fcdc/knowledge/reports/PAPER_H/local_global/SAMPLING.md). The arguments use the repository's constructive projection calculus, not a result imported from an external theory.

## Implementation and build evidence

New module AdmittedStarClassification.lean; principal endpoints positive_stride_classification and positive_canonical_read_iff. replay.txt recompiles all nine pinned pre-existing research sources and the wrapper; leanchecker replays the wrapper and its import closure. A temporary external audit enumerates constants from all ten isolated modules, including generated and private auxiliaries. See build.log, axioms.log, control.log and claim-gate.log. No active source or permanent audit was changed.

## Result and remaining obligations

Candidate-ready for the finite-star CL-219 obligation, subject to independent review and integration. The theorem classifies one prescribed finite star and response order. It does not derive an autonomous wait of three turns, common time across regions, or a full state return. Those distinctions are not additional premises or defects of the claimed equivalence. No duplicate child obligation is opened.

## Integration and paper placement

Paper H, local_global/SAMPLING.md. Promote the reviewed draft chain only after independent verification and scoped dependency checks, reusing any definitions already integrated. Keep the asserted classification separate from the distinct whole-carrier return and cofinal refinement questions.
