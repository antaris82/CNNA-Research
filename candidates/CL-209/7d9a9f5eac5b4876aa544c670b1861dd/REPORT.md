## Statement and scope

CL-209, native finite comparison on the actual named Ω-Haar energy completion at the same pin. Effective claim 7d9a9f5eac5b4876aa544c670b1861dd, reservation base 4280f990baae046c8cf91afd8ab545cda4cb83b5. Source replay f13003cb1c3a73d2630def394ac03a92ca72aa3f; only event files changed from the reservation base. Lean 4.35.0.

Let U be evaluation of any supplied finite primitive Response word. For an original state x and signed linear probe v, compare the actual read B(y,u) with B(x,v). The signed defect decomposes exactly into B(y-Ux,u)+B(Ux,u-Uv). Both orientations of the defect are bounded by ||y-Ux|| ||u|| + ||x|| ||u-Uv||. For exact state evolution, all signed reads agree exactly if and only if u=Uv. The explicit witness is the inverse word applied to u-Uv: its signed defect equals the energy of u-Uv. The probe and word are supplied; neither the probe family nor the clock is selected by this result.

## Reuse and dependencies

PrimitiveWordGroup supplies actual reversal and its right inverse. FixedArityWords supplies p3dk_primitive_word_pair. MetricComplexRoot and HaarEnergyNorm supply the existing distance, its symmetry, Cauchy–Schwarz and the norm. The duplicate search covered CL-209 CommonCompression, CommonModulus, FixedFrameReturn, WholeCarrierTransport and Paper H CLOCKS §§2–4 and LIMITS. CommonModulus provides the prior special normalized orthogonal-read obstruction, not the two-sided measured defect or this exact all-state converse. The prior 2η+ε transported-state estimate and paired-word exterior invariance are not rebuilt. The latter requires the existing paired-word hypothesis if used to obtain Uv=v.

## Derivation and countercheck

Dot authored the proof. Subtract the pairing preserved under the common word, inserting the one mixed read B(Ux,u). Cauchy–Schwarz separately bounds each resulting term; swapping the two differences bounds the opposite sign without changing distance. With y=Ux the first term vanishes. Feed the inverse image of the probe defect to U; reversal gives the defect itself, so the read difference is its nonnegative energy. Definiteness gives the converse. If u=Uv and y=Ux the difference is zero for every x, including x=0. For a fixed probe set u=v; exact preservation for every x then requires Uv=v, not identity on the whole carrier.

## Primary sources

No external theorem or continuum result is imported. The actual source anchors are listed in support.tsv. In-repository context: Paper H CLOCKS §§2–4 and LIMITS at the recorded source revision. In particular the analytic construction can choose inequivalent calibrations, so this finite estimate is not evidence that a target dispersion is forced.

## Implementation and build evidence

MovingReadBudget.lean contains the isolated proof. Targeted dependencies: lake build Phase3_0116.PrimitiveWordGroup ConsolidatedR87.MetricComplexRoot. Build log records exact source and kernel replay. The temporary, non-production ScanPrivate probe enumerates every constant by source module; axioms.log includes private auxiliaries. No Lean metaprogram in the candidate module.

## Result and remaining obligations

Partial CL-209. This supplies a finite cross-read estimate on the actual carrier and the exact fixed/co-transported signed-read criterion. It does not construct an intrinsic probe selection, uniform transport and state errors through a growing native refinement, pin-covariant continuum limit, boosts, a physical time unit or an autonomous clock. The still-open tasks already lie in CL-209 / CL-210 and the CL-213 transport follow-up; no duplicate is proposed.

## Integration and paper placement

Paper H, between the finite arithmetic and fixed/moving observable controls in CLOCKS. The proof uses the existing native pairing and word action, not the tree as an effective metric. This submission changes no production module or catalogue.
