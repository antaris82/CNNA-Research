## Statement and scope

CL-209, claim dd95000e8d4f40acb942c68f8b2831d2. Source baseline 145fa85c47244dee24f26c36b81c8b9bcb0724fe; isolated checkout f41c6d6425dde5f71b5e9f4049c71683234b5b56 is its event-only child. Pinned Lean 4.35.0. On one actual named Ω energy carrier, issue a primitive word C, an arbitrary middle primitive word V, and the reverse of C. For comparison maps S and G and a proposed returned vector y with S y=G(S x), the distance to y is bounded by the sum of input transport error, middle comparison error, and returned-state transport error. On the unit energy ball, if S and G preserve energy, one uniform transport tolerance η supplies both transport terms; the result is 2η+ε with middle error ε. Exact middle comparison gives 2η regardless of middle-word length. The extra number of actual reflections is exactly twice the transport-word length.

The theorem requires the comparison data and a bound on the actual transport word. It does not construct an exact primitive transport, provide its synthesis length, select the two frequency branches, or derive physical time.

## Reuse and dependencies

Phase3_0116.PrimitiveWordGroup has exact primitive reversal, append and pairing facts. ConsolidatedR87.MetricComplexRoot supplies the energy norm and triangle inequality. These stock facts do not directly carry a perturbation budget through a transport/execution/undo comparison. The previous CL-209 parallel banks already show how to avoid a channel-count penalty for orthogonal error components; their candidate is not reimplemented or imported here. The analytical approximation appendix of CR-dot-9ff1d87b698045a3964ee1f93d53bbbc and CL-213 may supply approximate successor words, under its distinct comparison hypotheses. Newer CL-264–267 concern connected words, clock calibration or fixed-sector limits; they are not this conditional native error ledger for an arbitrary middle word.

## Derivation and countercheck

Apply the actual transport C isometrically to both sides of the output distance. Exact reversal then reduces it to the distance between V(C x) and C y. Insert V(S x) and G(S x)=S y. The first distance is the input transport error by primitive isometry, the second is the given middle error, and the last is the transport error at y. Energy preservation of S and G and the comparison identity give E(y)=E(x); hence both points are in the same unit energy ball. No summation across the intermediate rounds is involved. In a separate exact rational planar control with a rotation C, identity S, and reflection V=G, the squared ratio of returned to outbound error is 2(1+cos θ) and tends to four as θ tends to zero; hence a universal factor below two cannot replace the bound even in the ordinary planar comparison. This control is not a claim that every planar operation is primitive on the selected Ω lanes.

## Primary sources

Project Paper H/order/TRANSPORT.md documents the exact comparison extension and separates it from legal word execution: https://github.com/antaris82/CNNA-Research/blob/145fa85c47244dee24f26c36b81c8b9bcb0724fe/knowledge/reports/PAPER_H/order/TRANSPORT.md . Project Paper H/CLOCKS.md §2 specifies the independent-lane comparison. The estimate here uses the native energy triangle inequality and exact reversal, not a spectral theorem or external dynamics result.

## Implementation and build evidence

FixedFrameReturn.lean is unregistered. Targeted pinned Lake dependencies, module compile, leanchecker replay, eight endpoint axiom probes and all-constants collectAxioms audit were executed. See logs. No production modification, extra axioms, Mathlib, native_decide, or classical choice.

## Result and remaining obligations

Partial CL-209. The fixed-frame error ledger and primitive overhead are native and exact. Applying it with vanishing errors to chosen lanes still needs the actual approximating transport family and scalar comparison on the same carrier. It does not establish a nontrivial intrinsic fixed-frame limit or covariant spectral dynamics. The relevant comparison and synthesis obligations are already tracked; no duplicate follow-up created.

## Integration and paper placement

Paper H, between the finite parallel word and chosen fixed-frame comparisons. Preserve the hypotheses at both ends of transport and the distinction between middle-word length and transport length.
