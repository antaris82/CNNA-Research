## Statement and scope

CL-28 / P08 (A01), native layer. Claim `e3b6130c8bd3477bba655ae4bd06fd4d`, base `2ee714951233d23e81fa0adcb17c17152238e9e2`, Lean v4.35.0. Let `b,d : TreeN` represent arities $p=b+2$, $f=d+2$ and let the actual named R249 angle be the base-sector compression of the partner cut. For $2\le p<f$, use the chosen finite commutator energy $\tfrac12\sum_\pi\|[A_\pi,D_g]\|_{HS}^2$ where $D_g$ is scalar on each balanced Haar block. The norm is computed by the rational tight frame, not by assuming the evaluation vectors are orthogonal. No choice of a fundamental energy or norm completion is claimed.

For a strict ancestor $u$ of $v$, let $d_0$ be their separation and $n=N-|v|$ the number of eligible cut depths below $v$. The weight is
$$
 c_{uv}(N)= C^2p^{1-2d_0}\sum_{r=0}^{n-1}p^{-3r},
 \qquad C=\frac{(p-1)(f-p)}{p^2(f-1)} .
$$
An empty cut range gives zero; incomparable blocks have zero coupling. The fixed seven-block binary/ternary window has the opposite-pair sums `88064/305`, `79872/305`, `79872/305` on `(ε,0,00,01)`.

## Reuse and dependencies

`RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix`: `r249_ancestor_matrix_entry`, `r249_block_below_fixed`, `r249_block_disjoint_zero`, `r249Coeff`. `R249_BlockPairing`: `r249_block_pair_same`, `r249_block_pair_distinct`, `r249_table_pair`, `r249_eval_pair`, `r249_eval_unit`. `r246_compression_pair` identifies pairing through the actual two components. `Rootless_Global.G440SelectedConeLaminarity` supplies `omegaHaarWordsSeparated_of_ne`, `omegaSelectedCone_iff_suffix`, `omegaSelectedCone_overlap_comparable`. `r248CEnergy` is the established profile energy, not an adjustable scalar. P08's independent analytic derivation and Audit01's rational witness were already documented; native pair, frame, sum and resistance certificates were not found. CL-32 already records the separate robust/gasket comparison; this attempt does not duplicate that entry.

## Derivation and countercheck

In each balanced block the evaluation coordinate $A(c)$ is pairing against the unit vector $e_c$. The nonorthogonal family is tight: the block inner product is $w\sum_j A(j)B(j)$, $w=1-1/p$. In particular $w\sum_j\langle e_j,e_c\rangle^2=1$. This allows computation of squared Hilbert–Schmidt size by weighting both coordinates by $w$, without square-root matrices or choosing an orthonormal basis. The native matrix entry at a shared descendant cut is the product of two evaluations and $\kappa=C p^{-(|\pi|-|u|-1)}p^{-(|\pi|-|v|-1)}$. Multiplying by (g$v$-g$u$) is precisely the commutator entry. Thus the frame double sum is (\kappa^2(g$v$-g$u$)^2), with no spurious $(p-1)^2$ factor. A block fixed by the cut compresses off-diagonally to zero by self-adjointness and block orthogonality; a disjoint block is killed by the partner projection. Laminarity excludes a common strict descendant cut for two incomparable blocks. Symmetry of $A_\pi$ gives equal squared contributions from the two ordered blocks; the factor $1/2$ counts them once.

The one-deep layer consists of $p$ first labels, with equal squared norm. Extending one more letter multiplies each squared entry by $p^{-4}$ and creates $p$ such terms, giving the factor $p^{-3}$. Lean's word order is reverse chronological; the first eligible cut is one letter below $v$, so its remaining length down from $u$'s chosen child is **$d_0$**, not $d_0-1$. This proves the finite geometric expression, without replacing the actual response coefficient by an arbitrary one.

Independently, Python `Fraction` generation of all 14 partner cuts, then exact Gauss–Jordan elimination, gave the same seven-node conductances and all three sums. The Lean witness does not trust that elimination: it independently enumerates the cuts and checks the product of both integer matrices in both orders. Their product is $4096\cdot305 I$: the grounded Laplacian is scaled by 4096 and its true inverse by 305. The root is fixed at zero; a unit current dipole has potential $G(e_i-e_j)$, so the resistance is $G_{ii}+G_{jj}-G_{ij}-G_{ji}$, with the ground row and column restored as zeros. The three nonzero conductance classes are $36,8,32$ in units $1/4096$, tied back to the native windows by `a01_actual_fixture_clears_denominator`. The unique maximal four-point sum violates the necessary tree condition. No extrapolation to the infinite free trace is warranted.

## Primary sources

- D. J. Klein and M. Randić, *Resistance distance*, J. Math. Chem. **12** (1993), 81–95, [original paper](https://math.pku.edu.cn/teachers/yaoy/Fall2011/KleinRandic1993.pdf), Secs. 1–2, in particular Eqs. (1.2) and (2.1)–(2.3): unit-current voltage and Kirchhoff/Ohm. This supplies the electrical interpretation; it does not supply CNNA's conductances or the finite certificate. We use a grounded invertible minor, rather than a full singular-Laplacian inverse.
- P. Buneman, *A Note on the Metric Properties of Trees*, J. Comb. Theory B **17** (1974), 48–50, [DOI](https://doi.org/10.1016/0095-8956(74)90047-1), [original scan](https://homepages.inf.ed.ac.uk/opb/homepagefiles/phylogeny-scans/metricproperties.pdf). Checked the original-source excerpt for Theorem 1 and the four-point criterion; a full line-readable extraction was not available. Only the necessary condition is used; for a weighted tree it also follows directly by splitting the four points edge by edge (an edge contributes equally to all three sums or to the same two largest sums). No literature-novelty claim.

## Implementation and build evidence

- `A01FiniteGram.lean`: exact rational square products and finite geometric sum.
- `A01ActualR249.lean`: native pair and tight-frame identities (`a01_actual_ancestor_hs_certificate`, `a01_frame_parseval`), zero cases (`a01_no_strict_right`, `a01_incomparable_blocks_zero`), actual descendant response (`a01_actual_descendant_cut`), nested cut-word summation and closed window coefficient (`a01_hs_window_conductance`, `a01_window_conductance_length`, `a01_window_conductance_closed`).
- `A01FiniteWitness.lean`: both grounded inverse identities, exact values, and `CNNA.A01.violates_four_point`.
- `A01BinaryCalibration.lean`: the exact native same-window bond classes in units `eps(12)`, compared to the independently enumerated finite integer coefficients.

`build.log` records pinned toolchain and exact source hashes. The registered R249 ancestor target built with 850 jobs (exit 0). All four candidates were copied byte-for-byte to a separate temporary directory; `lake env lean -R <scratch> -o <scratch>/<module>.olean <scratch>/<module>.lean` built them in dependency order, each exit 0 with no candidate warnings. `axioms.log` records an unregistered probe of all 81 public declarations, including definitions; only `propext` and `Quot.sound` occur. Std arithmetic uses kernel `decide`, not `native_decide`. `countercheck.log` records the separately run Python check (exit 0). Earlier drafts had rewrite and recursion-depth errors in the native geometric/calibration proofs and an opaque Std Rat reduction; those drafts are not claimed as checked and the final finite certificate uses integer denominator clearing. No full build or integration is claimed.

## Result and remaining obligations

Solved as an isolated native candidate. The four-point obstruction is for the finite selected commutator comparison energy, not for the primitive Green metric, a projective/infinite trace, or an intrinsic choice of physical metric. No new blocking or nonblocking proof obligation was discovered within scope. The companion comparison CL-32 is already tracked and remains independent; it is not an additional premise of this candidate. Next step: independent verification and integration under the repository protocol.

## Integration and paper placement

Standalone candidate; no production import or catalogue was edited. Integration requires the independent review and host validation specified in the workflow. Place as a finite response-derived geometry example in P08/A01, after the actual R249-to-Gram step, not as evidence for a primitive `Ω` distance or physical geometry.
