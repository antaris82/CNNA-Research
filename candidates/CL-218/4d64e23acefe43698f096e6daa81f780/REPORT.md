# CL-218 resubmission — the native four-column compound spectrum

## Statement and scope

Claim 4d64e23acefe43698f096e6daa81f780. Source base b6c694ebf6d3c41ac65563db64ffe97141621e5b; reservation 056bcf1f2692ab718494909eed086d16ffb12fe6. Native Lean 4.35.0. First attempt (claim 38478761abf844c7b46ccdbe631ab090, digest 02e5876e691568e3041daf76fb6963510dc4b8c0786b8fc3b546c92443023c5e) established native old/fresh overlaps, the width-independent visible energy ratio, and cancellation of the incoming hidden residual against forming star contrasts. This attempt binds the coordinate spectrum to the native active space.

For any strict finite views p<q<m, any node and any admitted incoming child, use the actual native steps U=R_P R_D and T=R_D R_E (E is the sum of all q admitted child-sector projections; it is not one child). On the common named energy completion write w for the incoming unit, r=Dw, y for the visible component of r, and z=Ey. Let ell=(p−1)(q−p)/(p²(q−1)), mu=(m−q)/(q(m−1)), rho=(p−1)/p. The four-column write map S(α,β,γ,δ)=αw+βr+γy+δz is injective. For every coordinate vector, T²U² S=S M, with M explicitly defined over the native reals. The shifted characteristic polynomial of M is
$$
\det((1+x)I-M)=x^4+[2(a+b)-ab\rho]x^2(1+x)+4ab(1-\rho)(1+x)^2,\quad
a=8\ell(1-\ell),\ b=8\mu(1-\mu).
$$
The endpoint actual_matrix_and_polynomial packages injection, the intertwiner, and this determinant. native_first_loss identifies the first actual return loss of w as a+b rho ell (5−20 ell+16 ell²), not merely a loss in a surrogate model.

## Reuse and dependencies

The earlier CL-218 StarOverlapDraft, CrossCouplingDraft, NativeStarCancellation, and CollectiveSpectrumDraft are read from their sealed first-attempt paths, not edited. The CL-219 StarCompressionDraft and CrossingSpanDraft are read from their pinned Paper H handoff; they are test dependencies, not integrated or claimed to have been independently reviewed here. support.tsv lists exact paths and byte hashes. Native registered dependencies are R249 middle-crossing/profile lemmas, Ω rebase/linearity, C103Frame, EdgeProfiles, and the native polynomial certificate checker. The existing conditional CL-225 compound obstruction is related and is not reproved here. The full ambient spectrum and theorem of physical time are not the target of this candidate.

## Derivation and countercheck

NativeFirstPlane makes the crossing line's named vector explicit. It computes the rank-two commutator on arbitrary ambient vectors, and hence U²'s exact displacement. Any vector orthogonal to the two incoming directions is fixed by the square. NativeStarReturn transports the cancellation to the actual rebased star and uses the full crossing range: the invisible incoming residual has exactly zero parent return under the star, not just zero read at selected ports. The star square fixes it. It also fixes a visible remainder orthogonal to every admitted child contrast, by self-adjointness, crossing range, and idempotence. NativeCompoundFrame/Closure verify the visible remainder and the restricted actions and prove that the span of w,r,y,z is invariant.

NativeCompoundCouplings proves that U² fixes y−rho r and mu y−z. T² fixes w−y and r−y. These two pairs of fixed remainders give the matrix without dividing by any square root. In NativeCompoundMatrix, the two-mode single-turn matrix is A(l)=[[4l−1,2l],[-2,−1]]. For the first square use A(ell)² on the pair (alpha,beta+rho(gamma+mu delta)), then subtract rho(gamma+mu delta) from the second coordinate. For the second square use A(mu)² on (gamma+alpha+beta,delta), then subtract alpha+beta from the third coordinate. NativeCompoundCoordinates proves these transformations on the actual vectors for arbitrary inputs in the block. The Gram table in NativeCompoundGram proves injectivity at all strict arity triples, by testing against the two residuals and the child-visible direction. No linear independence is inferred from a finite matrix fixture.

NativeCompoundDeterminant proves the block determinant identity with independent block entries first, then substitutes the two squares and their two response factors. This split avoids a resource-heavy direct expansion (the exploratory unsplit certificate was killed with exit 137 and is not counted as a pass). NativeCompoundEndpoint derives the actual first return formula with a separate factored certificate. Earlier experimental defeq, rewrite and recursion failures were repaired; the final replay is the only run used as build evidence.

controls.py independently multiplies exact rational 4×4 matrices, verifies the positive Gram determinant, the Gram isometry of each substep, five shifted determinant values and the actual first loss for 576 strict arity triples. Seven exact compensation controls check squared energy error 2/p despite persistent root compensation sum. These are tests of the formulas, not substitutes for Lean or for operator limits.

### Comparison: modal weights and limits

In the ordinary real Hilbert realization, the injected block has positive Gram and the finite word is orthogonal there. Complexifying this finite block to apply the usual spectral theorem gives real rotation planes. The loss roots ξ_f, ξ_s satisfy sum a+b−ab rho/2 and product ab/p; the previously certified coordinate discriminant is strictly positive in this parameter range. In this interpretation the fast return weight of the actual unit w is (d−ξ_s)/(ξ_f−ξ_s), now with d the native first-loss endpoint above; the slow weight is 1 minus this value. This formula uses the real-orthogonal decomposition, which is an analytical comparison, not a native complex spectral theorem. In the adjacent family q=p+1,m=p+2 the weights tend to one half, the leading angular ratio is 2√p, and at fixed word count both angles shrink. Scaling the repetition count is a separate choice.

For the cone comparison work in the edge Hilbert realization. The local contrast normalized to unit energy has squared distance 2/p from the corresponding signed interior edge. The finite root countercheck distinguishes disappearance of squared compensation energy from survival of its unweighted sum. To get a strong limit onto the fixed cone, approximate each fixed interior edge at its own root by this mode, use nesting to place it in a sufficiently enlarged cone sector, and extend via density and contractivity; exterior edges are annihilated. This is not operator norm convergence: omitted child labels give unit vectors in the cone on which each finite projector vanishes. Under the same edge representation assumptions the proposed cone-to-finite-sector-algebra distance is 1/2: every finite polynomial is its constant on two sufficiently large omitted edges, one inside and one outside, so any scalar on these two vectors has maximum error at least 1/2. I/2 attains the upper bound. These cone assertions are analytical checks with the representation/density premises stated, not imported into the native Lean extremal statement.

## Primary sources

P. R. Halmos, “Two Subspaces,” Transactions of the American Mathematical Society 144 (1969), 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5), Theorem 2, printed p. 385, checked in the [original article transcription](https://paperzz.com/doc/8683378/two-subspaces). It gives the generic two-projection block in classical Hilbert space, and does not specify these Ω sectors, the star transport, or the two-pair frame. The native proof here constructs the four directions and neither assumes a classical spectral decomposition nor imports one for the determinant.

## Implementation and build evidence

Run from the repository with the pinned Lean/Lake binaries on PATH: python3 candidates/CL-218/4d64e23acefe43698f096e6daa81f780/replay.py. It checks all support bytes, builds targeted registered dependencies, compiles the pinned support and ten new candidate modules into a fresh temporary import directory, runs leanchecker -v on each new module, probes public declarations, and runs the rational controls. build.log and axioms.log record the actual replay. No production Lake registration, no compiled artifacts, and no full-host or environment-wide private-declaration audit claimed.

## Result and remaining obligations

Requested native four-coordinate identification and its characteristic polynomial are proved on the observed invariant block. The full Ω operator is not claimed to have only these four directions; other star contrasts can remain active. Modal weights and strong versus norm cone and scale limits are tested above in the analytical comparison layer. No physical synchronization, choice of intrinsic tick sequence, or equilibrium follows. The already registered CL-219 and CL-225 carry their separate single-star resonance and compound middle-read tasks; no duplicate follow-up is needed for those.

## Integration and paper placement

Paper H, local/global supplement, after exact static overlap and full-star crossing geometry. Review both sealed CL-218 attempts and verify the referenced CL-219 source revisions before integrating the reusable native imports. The native polynomial belongs to the exact fixed-word block. Keep the weight interpretation, edge realization, and continuum limits separately labeled. This candidate is not an integration or independent verification.

Final isolated replay exit 0: 1146 targeted Lake jobs, ten new module kernel replays, 112 candidate public declarations with only propext and Quot.sound or subsets, zero warnings. Six support sources were checked by SHA-256 and compiled from pinned source. All exact control cases passed.
