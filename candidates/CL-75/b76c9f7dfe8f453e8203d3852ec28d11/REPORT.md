# CL-75 / P93: Dynamic Schur defect and a statically invisible pendant

## Statement and scope

Finite real matrices, boundary B, interior I. Write the symmetric block matrix as [P,Qᵀ;Q,D], with D positive definite, and let L map a boundary coordinate to its prescribed interior coordinate. The lifted quadratic form minus the Schur form equals Fᵀ D⁻¹ F, F=Q+DL. The defect is positive semidefinite and its kernel is exactly ker F. For M+τK, τ≥0, positive definite interior mass and positive semidefinite interior stiffness ensure D>0. A static harmonic lift satisfies K_IB+K_II L=0, so F=M_IB+M_II L is independent of τ. The harmonic position/velocity subspace is tangent to the finite wave vector field exactly when F M_red⁻¹ S=0, with S equal to the lifted stiffness and M_red the positive definite lifted mass. A positive definite full mass yields a positive definite lifted mass for an injective lift; the harmonic lift [Id;L] is injective by its boundary component. The Lean tangency statement is algebraic on the acceleration equations, not an ODE existence or time-refinement certificate.

For the three-vertex unit path and the four-vertex path plus unit pendant at its midpoint, with explicit unit mass at every vertex, the two full Schur reductions of K+zI agree at z=0. For every z>0 their difference (pendant minus plain) is d(z) times the all-ones matrix, where d(z)=1/(2+z)−1/(2+z+z/(1+z))>0. It is positive on the constant line and zero on the contrast line. The parameter is a nonnegative resolvent parameter, not a real-time frequency or an emergent physical mass.

Claim base e3c876a3320efb7776044627239d54c5ebe0ad53. Validation checkout 0663fa15d18412d660f529ab65d7128b7ecb2db6 (claim event only). Lean 4.35.0, isolated classical comparison.

## Reuse and dependencies

P93 in knowledge/reports/SPECTRAL_NETWORK_REVIEW.md already contains the analytic matrix and pendant statements. Phase3_0093.DynamicSchur proves LocalStar.cnnaDynamicPivotDefect (k d r z : QStar) (hd : d ≠ 0) and LocalStar.cnnaStarDynamicDefectNumerator (m s b : QStar). Both are transported through Bridge.RealEvaluation; scalar_schur verifies that one interior coordinate is literally the same scalar elimination. The native free-exterior anchor LocalStar.Rootless.omegaFiniteFreeResponse_exterior_zero (and exterior_cost_zero) in G0j24ExteriorEnergyVisibility addresses static energy minimizers on actual finite charts. The concrete finite unit graphs in this candidate exhibit the contrast on the matrix side; no embedding of an arbitrary graph into an Ω chart is used. Source and catalogue search found scalar and static anchors, not a formal version of the full matrix/tangency statement.

## Derivation and countercheck

Expand (Q+DL)ᵀD⁻¹(Q+DL): symmetry and the left/right inverses yield the lift-minus-Schur identity without requiring P itself to be positive. By positive definiteness of D⁻¹, the quadratic form vanishes exactly on ker F, and that is also the kernel of the defect operator. In the wave equations set U=M_BB+M_BI L. The lifted acceleration a must satisfy U a=−Sx and F a=0. Since M_red=U+LᵀF, these equations force a=−M_red⁻¹ Sx; conversely this acceleration solves both exactly if it has zero F residual. Merely requiring F=0 is stronger: for example a one-boundary one-interior unit edge with M=I has S=0 but F=1. The source proves the general criterion without this stronger assumption.

For the pendant, first eliminating vertex 3 changes the midpoint pivot from 3+z to 3+z−1/(1+z), which is 2+z+z/(1+z). An independent full 2×2 interior inverse in Lean proves that direct Schur elimination agrees with the resulting two-port response. The positive difference follows from strict ordering of the two positive pivots at z>0. exact_control.py independently builds the two weighted graph Laplacians and eliminates in both interior orders for the pendant, using exact fractions at 1,278 nonnegative parameters. It confirms the rank-one difference and the zero parameter equality.

## Primary sources

- Florian Dörfler and Francesco Bullo, “Kron Reduction of Graphs with Applications to Electrical Networks,” IEEE Transactions on Circuits and Systems I 60 (2013), 150–163, https://arxiv.org/abs/1102.2950. Checked original arXiv PDF section 2.1, equation (2.1) and Lemma 2.1 for the graph Schur convention and interior/boundary distinction. It does not imply the harmonic tangency condition or supply this pendant witness.
- R. J. Guyan, “Reduction of stiffness and mass matrices,” AIAA Journal 3 (1965), p. 380, https://doi.org/10.2514/3.2874. Bibliographic metadata and abstract verified; original full text was inaccessible in the consulted view. Cited for static reduction context, not as evidence for the defect or its kernel.

## Implementation and build evidence

DynamicSchurBridge.lean is isolated and imports the actual native scalar certificates and pinned Mathlib matrix theory. See build.log and the raw axioms.log. Targeted dependencies and an isolated kernel replay passed. Earlier elaboration iterations had matrix transparency and instance errors; the final run is warning-free. No full-project build or host acceptance is asserted.

## Result and remaining obligations

The matrix defect, positivity and kernel, harmonic acceleration compatibility and the exact pendant contrast are proved in the comparison layer. No new required sub-obligation was identified after duplicate search. The result does not construct an Ω mass law, physical clock, resonance-frequency response, or dynamic inverse reconstruction. Those are not assertions of CL-75. Related absorptive and measurement-channel obligations are separate. Independent review precedes integration.

## Integration and paper placement

Register as an isolated Mathlib comparison referring to P93 and the original native scalar certificates; retain the static native anchor and its scope. On actual integration record released source commit and host evidence, and keep finite resolvent comparison separate from native static chart and physical dynamics claims.
