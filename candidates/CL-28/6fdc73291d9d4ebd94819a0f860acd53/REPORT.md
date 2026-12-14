## Statement and scope

CL-28 / P08, native replacement of the reopened candidate. Claim base 7f4f9193d286ff5e9dd86a75b9ecfd412d79765a; reservation d4c61ae0250f318cf6c33bd840699f0a0a77961b; Lean 4.35.0. The comparison uses the actual R249 compressed angle on the named Ω Haar-response completion, with scalar block observation \(g\). The choice of the squared commutator energy and of the finite cut window is explicit. They are not axioms about the primitive Ω distance, a physical energy, or a time law.

Quantified natively over anchor \(o\), arities \(p=b+2,\ f=d+2\) with \(b\le d\), native words and balanced block coordinates. For a strict ancestor pair separated by \(D\) edges and \(n\) included extension depths beyond the deeper endpoint, the conductance is
\[
  c_{uv}(n)=C^2p^{1-2D}\sum_{j=0}^{n-1}p^{-3j},
  \qquad C=\frac{(p-1)(f-p)}{p^2(f-1)} .
\]
The commutator block multiplies this coefficient by \((g(v)-g(u))^2\). The Lean length parameter is the depth of the supplied word (the extra connecting letter is accounted for in the exponent). At \(n=0\) the sum is zero; if \(p=f\), the profile factor vanishes. Incomparable blocks have zero off-diagonal entries. The native squared frame sum evaluates the Hilbert–Schmidt comparison on the chosen finite balanced blocks; no infinite-dimensional Hilbert–Schmidt assertion is made.

For binary/ternary and horizon \(N=3\), the seven retained addresses are all native binary words of depth at most two. The resistances on \((\epsilon,0,00,01)\) (forward notation) have pairing sums \(88064/305,\ 79872/305,\ 79872/305\). Lean proves a strict unique maximum in **QStar** and hence negates the top-tie condition. It also checks the two-sided grounded inverse of the Response-derived matrix and the grounded dipole and voltage-drop identities.

## Reuse and dependencies

The R249 side reuses `r249_ancestor_matrix_entry`, `r249_block_pair_same`, `r249_block_pair_distinct`, `r249_table_pair`, `r249_amp_balanced`, `r249_amp_selected`, `r249_block_below_fixed` and `r249_block_disjoint_zero`, plus `r246_compression_pair` and the selected-cone laminarity lemmas. R248 supplies `r248CEnergy` and the actual cut words. The dyadic calibration reuses `eps_add`, `eps_succ_add`, `twoPow_add` and `natCast_twoPow_mul_eps_add`; the signed certificate uses the existing `TreeQ.ofZ` additive and multiplicative identities. The prior sealed CL-28 attempt is unchanged. The production search found G566/Phase3_0016 commutator estimates and the actual R249 blocks, but not this finite cut aggregation and grounded resistance construction. P08's independent analytic derivation was used as a control, not as kernel evidence.

## Derivation and countercheck

`a01_frame_unit_square` and `a01_frame_hs_dyad` account for the balanced block Gram form at arbitrary arity, not a rank-one assumption about the whole block. For each cut, `a01_actual_descendant_hs_certificate` identifies an actual compressed commutator block by its native pairing and gives its frame energy. Using `TreeN` recursion and `FinSum.sumC`, `a01_layer_is_cut_sum`, `a01_hs_window_conductance` and `a01_window_conductance_closed` aggregate precisely the chosen descendants. Each additional level multiplies the weight by \(p^{-3}\): \(p\) possible descendants and \(p^{-4}\) from the two squared decay factors. Self-adjointness treats the opposite orientation; the factor \(1/2\) compensates double-counting in the full ordered pair sum.

The seven addresses are indexed by `Option (Child two × Option (Child two))`, with explicit native-word map, injectivity and depth exhaustion. The cut weights are \(9,2,8\) in units \(2^{-10}\) for root-child, root-grandchild and child-grandchild on its own branch; `a01_actual_fixture_clears_denominator` certifies this calibration for every pair. After grounding the empty word, each branch has scaled minor and inverse numerator
\[
    L_0=\begin{pmatrix}25&-8&-8\\-8&10&0\\-8&0&10\end{pmatrix},
    \qquad M=\begin{pmatrix}50&40&40\\40&93&32\\40&32&93\end{pmatrix}.
\]
Both products equal \(610 I\) in native signed paths, and the proof is transported through `TreeQ.ofZ` before division by the proved-positive normalizer \(610\cdot 2^{-10}\). The checked ground inverse is therefore \(M\cdot512/305\). This is denominator clearing in the existing number tower, not a second representation made of Lean's built-in integers. `a01_fixture_dipole` proves that columns of the grounded inverse give the unit-source difference on every nonground row; `a01_fixture_voltage_drop` recovers the resistance formula. The checked sums are \(172\) and twice \(156\), each times \(512/305\). A separate Python Fraction control enumerated all fourteen cuts without using the closed conductance formula, checked all 36 entries of both inverse products and recovered the displayed pairing sums. It is not imported, trusted or required by Lean.

## Primary sources

- Peter Buneman, *A Note on the Metric Properties of Trees* (1974), JCT B 17, 48–50, DOI [10.1016/0095-8956(74)90047-1](https://doi.org/10.1016/0095-8956(74)90047-1). [Author's scan](https://homepages.inf.ed.ac.uk/opb/homepagefiles/phylogeny-scans/metricproperties.pdf), pp. 48–49: weighted path distances obey the top-tie condition; Theorem 2 gives the converse for metrics. Only the necessary condition is used to interpret the witness.
- D. J. Klein and M. Randić, *Resistance Distance* (1993), J. Math. Chem. 12, 81–95, DOI [10.1007/BF01164627](https://doi.org/10.1007/BF01164627). [Paper](https://math.pku.edu.cn/teachers/yaoy/Fall2011/KleinRandic1993.pdf), §3, Theorem A: a dipole voltage drop agrees with the inverse Laplacian on the mean-zero space. Here a pinned representative is used instead; the potential difference is the same gauge-independent quantity. The conductances here are derived from specified Ω coupling coefficients rather than supplied as initial resistors. This is a distinction of construction, not a novelty claim about resistance distance or the tree criterion.

## Implementation and build evidence

Four isolated files: `A01FiniteGram.lean`, `A01ActualR249.lean`, `A01FiniteWitness.lean`, `A01BinaryCalibration.lean`. All staged source bytes were compared with an isolated replay copy. The registered R249/R228/G440 dependency target ran with exit 0 (850 jobs); pinned Lean compiled all four candidate modules with exit 0, no candidate warnings. `build.log` records the toolchain, SHA-256 values, invocation and results. `axioms.log` contains 120 public probes, all restricted to `propext` and `Quot.sound`. No `Nat`, `Fin`, `Int`, `Rat`, Mathlib, classical choice, `native_decide`, `sorry`, or raised recursion limit in the candidate. The closed signed-path checks use `decide +kernel` with the existing native decidable equality. During drafting, deciding expanded quotient-arithmetic expressions directly hit default evaluator limits; the signed-path proof with explicit homomorphic transport replaced that approach. No default project build or host acceptance is asserted.

## Result and remaining obligations

Candidate ready for independent review, not integrated. The finite non-tree witness and the specified R249 window coefficient are proven. No new blocking child was found. The separate primitive path-distance four-point theorem, limit stability and quantitative comparison separation already have CL-32; link that entry rather than duplicating it. No scalar trace renormalization for all windows, canonical Ω metric, Sierpiński identification, all-arity dynamics or continuum limit is claimed.

## Integration and paper placement

After independent review, consider the two auxiliary finite/native arithmetic modules below the R249 composition and binary calibration modules. Existing production modules remain untouched. Catalogue the exact finite result under P08 in the Response-geometry thread, with CL-32 as the related primitive-metric comparison. The resistance identification and finite witness are mathematical; no physical interpretation or manuscript release is requested by this submission.

