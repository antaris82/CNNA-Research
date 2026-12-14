# CL-93 / EW-O1 — Actual adjacent sibling compression, generators and three-mode Gram

## Statement and scope

Claim `5f645412c86b41028a9129cc0377ecfb`; base `ca8611db1387bc9522dcf97ee196d4adf07d3e06`; reservation commit `71811e0726bbc18670d2637d22adfc81f8fb690b`. Native Lean 4.35.0. Work on the actual named Ω Haar-response completion, with fixed anchor `p`, native arity (P=k+2), actual parent projection (Q), actual adjacent sibling projections (A_i), and native visible unit modes (e_i). For distinct siblings write (lambda=(P-1)/P^3), (g=-1/(P-1)), (C_i=Q A_i Q), (K_i=[Q,A_i]), (d_i=K_i e_i), and (delta=-lambda^2g). No free physical coupling, clock, joint update word or event rule is selected.

- (C_i e_i=lambda e_i), and (C_i e_j=-P^{-3}e_i) for distinct siblings. For arbitrary actual carrier input (x), (C_i C_j x=lambda^2g\langle e_j,x\rangle e_i). Thus the ordered read on (e_j) by (e_i) is (lambda^2g(1-g^2)) for the composition difference. For (P>2) it cannot vanish. At (P=2), (e_j=-e_i) for the two distinct siblings, and the compressed operators commute **on the entire named carrier**, not merely on the two displayed test vectors.
- (K_i e_j=g d_i) for distinct siblings, with energy (g^2lambda(1-lambda)). The visible and dark Gram blocks have respectively unit and (lambda(1-lambda)) diagonals, (g) and (delta) off-diagonals, and zero mixed entries. There are exact energy formulas for arbitrary real weights on three distinct visible or three distinct dark siblings. Projected coefficient coordinates need not be an orthonormal basis or even independent; no fictitious third binary sibling is introduced.
- The full actual operator bracket, with order (K_iK_j-K_jK_i), is
  [
  [K_i,K_j]x
     =delta(\langle e_i,x\rangle e_j-\langle e_j,x\rangle e_i)
       +g(\langle d_i,x\rangle d_j-\langle d_j,x\rangle d_i).
  ]
  The same visible order read as for the compressions is nonzero for (P>2). The binary generators themselves do **not** commute: the dark read (\langle d_i,[K_i,K_j]d_j\rangle) is strictly positive in Lean. Substituting (P=2) in the exact formula gives (3/256), separately checked with rational arithmetic.

## Reuse and dependencies

- `Phase3_0202.FoilMultiChannelSpectrum` supplies `ffMCSibV`, `ffMCSibCut`, `ff_mc_sibling_compressed` and the existing row/spectrum results. The submitted compression is exactly `omegaHaarAngle`, including the **right** parent projection on general input; (Q A_i) alone agrees only on parent-fixed vectors. The previous working draft in `knowledge/reports/PAPER_E_CANDIDATES/2026-12-14-OSCILLATORS/` supplied initial proof attempts, not validation.
- `Phase3_0201.FoilO4GlobalClock` supplies the exact global rank-two generator, unit attainment and the commutator energy. `Phase3_0200.FoilNativeFlow.ff_foil_adjacent_native_lambda` supplies the native adjacent response scale. `RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing` supplies the actual Gram, unit and parent-fixed statements; there is no replacement ℓ² normalization.
- `p3gp_sibling_disjoint` in `Phase3_0148.GenesisEdgePreparation` applies to the actual singleton descendant anchors. `omegaHaarCompletion_reminimize_disjoint_pair_zero` and `omegaHaarCompletion_reminimize_disjoint_zero` give actual orthogonality and the zero opposite product. The bracket is the existing `omegaHaarOperatorBracket` from G567, not a second convention.
- The contemporary CL93 independent algebra handoff was checked against the candidate formulas. This is not a review decision on this manifest. CL-57 already addresses different orthogonal-plane and density questions; CL-94 and CL-95 remain separate clock/beat obligations. Existing collective/contrast spectra and cross-depth Lie endpoints are not duplicated or used as unsupported coupled dynamics.

## Derivation and countercheck

The visible Gram (g) comes from native evaluation-pairing, and multiplying by the native (lambda) produces the signed compressed coefficient. For the global product put (y=A_jQx). Since (A_i y=0) for distinct cuts and (Qd_i=0), projecting (K_i y) gives both (-C_i C_j x) and (-\langle d_i,y\rangle e_i). Self-adjointness, disjointness and the compressed cross action reduce the coefficient to (lambda^2g\langle e_j,x\rangle). This avoids suppressing the common-fixed part of an individual compression. At (P=2) unit norms and overlap (-1) prove the actual linear relation (e_j=-e_i) via vanishing squared norm. For (P>2) the native order and inverse laws make (g) nonzero and (1-g^2) strictly positive.

Each (d_i=C_i e_i-A_i e_i) is parent-dark. In the pair of dark differences, the two mixed projected terms agree by self-adjointness, whereas the two uncompressed descendant images are orthogonal; the surviving coefficient is (-lambda^2g). The actual rank-two generator acts on (d_j) by (-delta e_i). Expanding the native bracket and preserving the composition order gives the stated four dyads. The binary dark read is the difference of squares of the dark diagonal and off-diagonal entries; a native positive factorization proves it does not vanish. Triple energy is computed by actual bilinear expansion, not as the Euclidean norm of coefficients.

The independent Fraction script checks 374 ordered pairs for (P=2) through (64), including skewness against the actual-form nonorthogonal Gram, and 7,750 exact triple-energy coefficient checks. At (P=2) the raw formal-coordinate difference is compared using the Gram, because the visible chart has a null direction. These finite controls do not establish the binding to Ω; the exact Lean statements establish it.

## Primary sources

- P. R. Halmos, *Two Subspaces*, Trans. Amer. Math. Soc. 144 (1969), 381–389, [primary PDF](https://www.ams.org/tran/1969-144-00/S0002-9947-1969-0251519-5/S0002-9947-1969-0251519-5.pdf), DOI 10.1090/S0002-9947-1969-0251519-5. Theorem 2, checked: the generic two-projection block has complementary cosine and sine contractions. It is a comparison for one adjacent pair, not a source for the three-cut Gram and not an imported hypothesis about our carrier.
- Matthew Fickus and Courtney A. Schmitt, *Harmonic equiangular tight frames comprised of regular simplices*, Linear Algebra Appl. 586 (2020), 130–169, DOI 10.1016/j.laa.2019.10.019, [primary preprint](https://arxiv.org/pdf/1903.09177). The projection overlap multiplication in equation (22) and the displayed rank-one product example following Theorem 4.2 were checked as comparisons. Their difference-set and tensor-product setting is not a premise here; the visible and dark overlaps used above are derived on the actual Ω carrier. No literature novelty or external peer review is claimed.

## Implementation and build evidence

Five isolated modules: `SiblingCoupling`, `SiblingDarkGram`, `SiblingOrder`, `SiblingInteraction`, and `SiblingBinary`. The registered targeted dependency build replayed 1,140 jobs successfully; the five candidate files passed without warnings. `AxiomCheck.lean` queries 43 public endpoints; 39 use only propext and Quot.sound, 3 only Quot.sound, and 1 only propext. No Mathlib, classical choice, native_decide, sorry, new axioms or raised compiler limits in the candidate. A discarded exploratory attempt to decide the entire binary rational expression directly was killed; the submitted binary proof instead uses a symbolic inequality and a small polynomial identity and was freshly replayed. See `build.log`, `targets.log`, `axioms.log` and `exact_reference.log`; run `bash replay.txt <absolute-candidate-path>` using the pinned toolchain.

## Result and remaining obligations

Solved as an isolated native candidate. The signed cross scale, order distinction, binary separation between compressed operators and actual generators, actual dark Gram and full bracket, and three-mode Gram/energy are supplied. No required new blocking child within CL-93. A common time scaling, a coupled global switching schedule, and event/readout law are neither established nor inferred from a nonzero bracket. No integration or final release is claimed.

## Integration and paper placement

Register as a downstream leaf of the current native adjacent response and multichannel chain only after independent verification and integrated host evidence. Attach the exact arity, disjointness and nonzero hypotheses to EW-O1 in Paper E. Leave the broader chronology and detector discussion as separate research. The binary difference shows why compression alone cannot diagnose commutativity of the underlying generators.
