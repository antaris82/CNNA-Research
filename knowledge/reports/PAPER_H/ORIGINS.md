# Paper H · Where the spin-closure question came from

## Documentary record

The primary source here is [J. Seeck (ed.), *The Relational Spin-Closure Hypothesis*](https://github.com/antaris82/The_Relational_Spin-Closure_Hypothesis/blob/8608c22660a4673c90a76667b18f632385ad92d2/Supplementary/Relational_Spin_Closure_Hypothesis.pdf), 27 pages. The title page dates this revision to 13 September 2026. PDF metadata records generation on 14 September. The copy retrieved on 19 December 2026 matched the pinned GitHub blob `be0aaeb7325e6fae679b2b5b05f30a68e0e1577b` (SHA-256 `f870ee3205ae1a140768f2f93c52ce81b11d54862f08f835b327551665e89c9d`). Page numbers below refer to that revision. Its “Paper I” is the companion *A Conditional Construction of Lorentzian Geometry from Euclidean Three-Space*.

The [source repository's introduction](https://github.com/antaris82/The_Relational_Spin-Closure_Hypothesis/blob/8608c22660a4673c90a76667b18f632385ad92d2/README.md#L10-L32) names two earlier experiments, *Intrinsic Branching from a Derived Lorentz Structure* and *Split Complex Lorentzian Dynamics*. Its [decoupling audit](https://github.com/antaris82/The_Relational_Spin-Closure_Hypothesis/blob/8608c22660a4673c90a76667b18f632385ad92d2/LEGACY_DECOUPLING_AUDIT.md) reports that the active Spin development can build without those historical trees. This documents the genealogy claimed by that project. It establishes neither priority nor a source dependency of CNNA. The comparison below uses [CNNA at b958a99](https://github.com/antaris82/CNNA-Research/tree/b958a992e8235a604a8268c74121b111e19ee896). It is a reading of sources, with no new kernel replay of the external project.

## What was being proposed?

The original question was whether the **same local Lorentz model** can support different physical situations through state and transport variables determined together. Hypothesis 3.1, p. 7, asks for a classical configuration space, a gauge action and an equivariant constraint $C$ whose target zero is fixed. The quotient $C^{-1}(0)/G$ must contain nontrivial solutions. The local model stays fixed. The hypothesis leaves $C$ to be constructed. Section 3.5, p. 13, gives neither a primitive clock nor a quantization prescription.

| September source | Mathematical content and remaining input |
| --- | --- |
| §1 and §2.1, p. 4, (2.1)–(2.7) | Positive Euclidean three-space is the starting input. The paravector quadratic form, Clifford algebra, central double cover and six-dimensional orthogonal algebra belong to the companion construction. The choice of three dimensions is already present. |
| §§2.2–2.6, pp. 5–6, (2.8)–(2.29) | A smooth quotient requires suitable charts and gluing hypotheses. The projected Spin cocycle and tangent transitions require a compatible soldering isomorphism to obtain a metric. The displayed periodic family lies in one gauge orbit and corresponding solderings preserve the metric. The conclusion is specific to that family. |
| §§4.1–4.5, pp. 13–15 and status table pp. 23–24 | The revision reports the smooth Lie groups, Clifford commutator and differential of the projection as formalized in subsequent work. It lists the local connection laws, curvature and torsion as open there. These are historical status labels. |
| §§3.3–3.5, pp. 9–13, (3.5)–(3.12), (3.25)–(3.32) | Scaling prescribed link generators gives a comparison parameter. The unit shell is dimensionless. Physical duration, a mass scale and an evolution transverse to a gauge orbit require separate arguments. |

As the text after (3.13), p. 10, already specifies, a sign qualification matters in (3.10) and (3.20), pp. 9 and 11. For a fixed axis and **signed** rapidity, $\operatorname{arcosh}(\varepsilon)=|\eta|$ while $\operatorname{arsinh}(\pi_\parallel)=\eta$. The energy-only inversion requires a nonnegative branch or additional direction data.

## Which parts transfer to CNNA?

The external [Spin core](https://github.com/antaris82/The_Relational_Spin-Closure_Hypothesis/blob/8608c22660a4673c90a76667b18f632385ad92d2/RequestProject/Spine/E1/Core.lean) packages the general cover in `spin_double_cover_bundled`. In CNNA, under `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/`, the classical comparison `Kinematics/Task11SpinSurj.lean` gives `spinLor_surjective_onto_GLor`. The quantifier over all Spin representatives matters. In `Bridge/MarkedSpin/CL40Rotation.lean`, `actual_rotation`, `marked_proper_lorentz` and `marked_fixed_axis` concern the specific marked lifts. Their images fix the unit vector.

**A finite test of the original proposal.** On a connected graph with inverse reverse links, transport a base vector along paths. Independence of path is equivalent to invariance under all based loop products, by concatenating one path with the reverse of another. Thus if every link is realized by these marked maps in common coordinates, the constant unit section satisfies every edge. The conclusion survives vertex changes of frame by transforming the section with them. Nonidentity loop products are possible while the frustration test (5.12), p. 16, fails. This conditional control leaves other link assignments open.

The native theorem `r177Lorentz_twistedPair_generates` in `Interfaces/LocalGlobalBridge/Rootless_Global/G661HaarLorentzLieGeneration.lean` uses a specified pair of signed bivectors, four strictly positive coefficients and a unit coordinate pair. Lie generation for those inputs does not identify the links of the preceding test. Likewise Paper G's `knowledge/reports/PAPER_G/dynamics/TIME.md` studies counting and shift covariance on a chosen arm. Relating a geometric motion to this observable evolution requires an explicit action on the same algebra and a state and spectrum test.

## A sharper test for back-reaction

Equation (3.30), p. 12, permits an infinitesimal solution with both components nonzero. Even uncoupled constraints pass this test. Take $x,y\in\mathbb R^2$ and $C(x,y)=(x_1,y_1)$. The simultaneous variation $\delta x=\delta y=(0,1)$ lies in the kernel. Each sector remains independent. Equation (3.32) assumes additional invertibility on stated subspaces.

For the proposal on pp. 16–18, a discriminating check is to vary admissible state data at fixed initial links and exhibit a changed gauge-invariant loop observable later. Test the reverse dependence with a state observable as well. Keep the evolution law and external controls fixed, verify constraint propagation, and distinguish physical changes from gauge motion. A driven calculation with fixed links, (5.16)–(5.18), cannot demonstrate the state-to-link direction. Equation (5.19) specifies the desired form of a coupled system.

Finally, positive edge weights make $J$ in (5.14) a measure of incompatibility. Criteria 6.1–6.7 and §6.2, pp. 18–19, require independent derivations of dynamics, scales and any gravitational source. The proposed observational comparison needs both massive trajectories and lensing from a common effective geometry. Neither a mismatch nor a normalized shell supplies that geometry.
