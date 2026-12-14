# CL-88 / P06: uniform Haar detail realization, Toeplitz Gibbs states, and critical moments

## Statement and scope

Claim `5b78e35e672546bba3481a202c2d72ca` binds source commit `8c3380fa58dc90d3eab935fa1b3420da88d23e63` and baseline SHA-256 `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`. Lean 4.35.0. All arities q≥2. The chosen **classical** Haar-detail Hilbert space is the completion of the finite span of uniform weighted cylinder details, with genuine zero-sum child vectors and the q-ary cylinder weights. It is not the native full edge carrier. Its degree-n basis has exactly (q−1)q^n vectors and the native intensity rate is this same number. On this basis, prefix creation has orthogonal ranges, and the sum of the range projections misses precisely the root-fibre vacuum. The normalized generator is G=log(Λ/(q−1))=n log q. For β>1 its Gibbs partition is (q−1)/(1−q^(1−β)), and word moments are δ(u,v)q^(−β|u|). Their right limits at β=1 are the critical Cuntz gauge moments. No numerical or physical temperature is assumed.

## Reuse and dependencies

The native endpoints are `r181HaarMultiplicity_rate`, `r181HaarCumulativeCount_closed`, `r182CountingTotal_closed` and the existing `Bridge.InverseHaar` scalar evaluation and level type `Mode q`. `WordLevels` supplies the exact (length-preserving) word port and identifies the actual native level counts and rate with its dimensions. Unlike the independent P96 candidate, no unintegrated comparison module is imported. The weighting theorem `uniform_cell_weight_native` binds the actual `omegaSectorCylinderWeight` to the cell weight. The native prefix action is not assumed to be a primitive Response word. The Mathlib ingredients are complete scalar Hilbert lp, finite orthonormal bases, adjoints, and standard geometric series / real log and exp.

## Derivation and countercheck

1. A child detail is a vector in the kernel of the actual coordinate sum on q children, of dimension q−1. Its norm at a parent of length n uses the uniform mass q^(−n−1) per child cylinder. Different parent summands are orthogonal; the weighted cylinder embeddings have dense linear span in the chosen detail completion. An orthonormal basis is built from the finite contrast fibres and transported to complex word coefficients. No premise of an already-existing full boundary ONB is needed. This is a named cylinder-detail realization; no equivalence with a separately defined product-measure L2 or global edge completion is claimed.
2. On word coefficients the prefix embedding pushes forward by append on the left. Its Hilbert adjoint reads back along that prefix. One-letter ranges cover exactly the nonempty words; the root copy remains as the vacuum. These maps and the exact defect identity are transported to the chosen uniform Haar carrier. The real logarithmic diagonal graph is closed, with the normalized native-rate logarithm on its graded basis.
3. Group the Boltzmann weights by their exact degree multiplicity. Normalization uses a convergent geometric series precisely on the supercritical side, with the critical partition divergent. A bounded positive normalized Gibbs functional is built explicitly from its summable diagonal. Diagonal coefficients of S_u S_v* vanish unless u=v and the address lies in the prefix cylinder; summing by prefix reindexing gives the word moments and the cyclic balance for word monomials. The native critical count per level is also verified separately.
4. The finite Gibbs functionals see the vacuum with strictly positive mass 1−q^(1−β), so no such functional can factor through a map killing the vacuum. The critical moment limit instead satisfies the Cuntz refinement Σ_a m(ua,va)=m(u,v) and its vacuum mass tends to zero. This is a limit of moments, not a trace-class density at β=1. The equality of these moments with the abstract quotient KMS state uses the cited external theorem; Lean does not assume or purport to develop the universal Cuntz C*-algebra. An exact finite comparator replayed 3240 rational refinement and moment fixtures for arities 2–5, including unequal word lengths and the vacuum case.

## Primary sources

A. an Huef, M. Laca, I. Raeburn and A. Sims, [KMS states on the C*-algebras of finite graphs](https://arxiv.org/abs/1205.2194), Proposition 2.1 (gauge word criterion), Theorem 3.1 (Toeplitz Gibbs construction), Theorem 4.3 (critical quotient). The graph with one vertex and q loops gives the coefficient q^(−|u|). D. Olesen and G.K. Pedersen, [Some C*-dynamical systems with a single KMS state](https://doi.org/10.7146/math.scand.a-11740), Math. Scand. 42 (1978), 111–118, Theorem 2, establishes the unique abstract Cuntz gauge KMS state. In the unscaled gauge convention the critical inverse temperature is log q; in this proof the logarithmic degree generator absorbs that scale, so the parameter is β=1. These references identify the quotient limit, not the native Ω count or a physical temperature.

## Implementation and build evidence

Nine isolated files in replay order: `WordLevels`, `WordToeplitz`, `GibbsWeights`, `GibbsMoments`, `GibbsCyclicity`, `WordGenerator`, `NormalizedGauge`, `UniformHaarBoundary`, then `BoundaryGaugeBinding`. Main endpoints include `native_multiplicity_eq_word_level_card`, `uniform_cell_pair_native`, `uniform_cells_dense`, `uniform_toeplitz_defect`, `normalized_gibbs_partition`, `boundary_gibbs_word_limit` and `finite_gibbs_no_vacuum_quotient`.

Run from the pinned Mathlib bridge with a clean output directory and `LEAN_PATH=<dir>`: `lake env lean --root=<dir> -o <dir>/<module>.olean <dir>/<module>.lean`. The targeted prerequisite graph completed 3036 jobs; `targets.log` records the first targeted run and `build.log` the clean candidate replay and rechecked prerequisite command. `axioms.log` records 127 probes for all public named declarations; only approved comparison axioms occur. No full-project, productive integration, or external review PASS is claimed.

## Result and remaining obligations

Resolved for the selected cylinder-detail comparison and the stated word-moment interpretation, pending independent review. No required new child was found within that scope. A full abstract Cuntz quotient library, a trace-norm limit, an identification with a separately imported boundary measure space, all-native operator-algebraic KMS, physical temperature, and global type III are not claimed.

## Integration and paper placement

Register only in the comparison project near the existing inverse Haar and scalar bridge, preserving the distinct native and classical statuses. Bind P06 to the native count and weight identities, the concrete Toeplitz and normalized Gibbs theorems, and the external Cuntz quotient comparison. Candidate status is not a native paper release.
