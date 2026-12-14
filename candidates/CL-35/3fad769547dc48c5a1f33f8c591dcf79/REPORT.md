## Statement and scope

CL-35 (P31/P33), native Lean v4.35.0, claim 3fad769547dc48c5a1f33f8c591dcf79, baseline commit 7c32cba3f6fe2470a366d996ce7def9efa172bd8. For a finite uniform depth-\(N\) cylinder sector with positive arity \(q\), the actual finite Haar cylinder energy is
$$
\mathcal E_N(F,G)=\frac12\sum_{x,y}\mu_N^2\,J(x,y)
   (F(x)-F(y))(G(x)-G(y)),\qquad \mu_N=q^{-N}.
$$
Here \(J=\texttt{r186JumpKernel}\) is the existing response kernel (zero on the diagonal), not a newly specified adjacency. For \(q\ge1\) its weights are nonnegative. Every rational 1-Lipschitz scalar contraction, in particular the native \([0,1]\) clamp, decreases \(\mathcal E_N(F,F)\). The theorem only needs the difference inequality; the usual extra condition \(C(0)=0\) is not needed for this finite difference energy.

For rational \(t\ge0\), the actual G721 implicit step acts on these finite cylinders as a positive, unital map. It commutes with lifting the same cylinder by one level; pointwise positivity is proved for finite cylinder data, not for an unspecified order on the entire completion.

## Reuse and dependencies

- G600: \`r165CylinderEnergy\` and energy recursion; G602/G605: \`r165DensityMatrix_offDiagonal\`, \`r166IndicatorMatrix_offDiagonal\`, finite energy bilinearity and refinement. G723: \`r186JumpKernel\` and \`r186JumpKernel_scaled\`. G266 supplies the duplicate-free exhaustive cylinder enumeration. No primitive-tree graph is introduced.
- G398: native level mean, lift, detail, synthesis/analysis and the zero-mean detail. G605 supplies mean/lift scaling. G452/G721: \`omegaHaarLevelMultiplier\`, \`omegaHaarCompletedMultiplier_embed\`, \`r186ImplicitStep\` and exact inverse on the finite core. The catalogue's 0137 positive Markov semigroup already exists analytically (P31); this attempt does not duplicate it.

## Derivation and countercheck

Expand the actual finite form on the indicator basis and use that its constants have zero energy to get zero row sums. On separate words the G605 coefficient is exactly \(-\mu_N^2J(x,y)\). Subtracting the row sum removes the diagonal; exchanging the two finite summations and averaging gives the formula above. The existing scaled kernel is nonnegative since its positive denominator is \(q+1\) and its numerator is \((q-1)(q\,q^{2k}+1)\) at common-prefix length \(k\). Refined cylinder pairs give the same energy by the existing refinement law.

Write \(\rho_n=(1+t\,\lambda^{\mathrm{depth}}_n)^{-1}\), where the constant slot has \(\lambda^{\mathrm{depth}}_0=0\) and \(\lambda^{\mathrm{depth}}_{n+1}=(q-1)q^n\). The existing analysis/synthesis gives the recurrence \(T_{n+1}f=L(T_n M f)+\rho_{n+1}(f-LMf)\), for the native one-level lift \(L\) and mean \(M\). Lean checks the equivalent positive mixture recursively: \(T_n f=\rho_n f+R_n f\), with \(R_0=0\) and
$$
R_{n+1}f=L\big(R_n(M f)+(\rho_n-\rho_{n+1})M f\big).
$$
All successive coefficient differences are nonnegative. Unrolling gives exactly the P31 conditional-expectation weights, without choosing a time-continuous stochastic law. The depth multiplier is identified first on the actual finite potential carrier and then with G721 on its embedded cylinders, not by comparing spectra alone. Depth zero and \(q=1\) give zero jump form and the identity step; \(t=0\) also gives the identity.

The independent rational countercheck covers arities 1–4, depths 0–3 and four values of \(t\), comparing jump-generator action with the finite Haar expansion on every indicator, and checking the implicit equation, coefficient normalization and the clamp inequality.

## Primary sources

- A. D. Bendikov, A. A. Grigor'yan, C. Pittet, W. Woess, *Isotropic Markov semigroups on ultra-metric spaces*, Russian Math. Surveys 69(4) (2014), 589–680, [DOI](https://doi.org/10.1070/RM2014v069n04ABEH004907), [original paper](https://www.mathnet.ru/links/57e0628e5b19b456d47f679e231aec1d/rm9602_eng.pdf). Consulted §§2.1–2.2 (averaging and Markov operators) and §3.3, equations (3.11)–(3.12) (integral jump kernel and bilinear energy). Their general measure-space result derives the form from an isotropic heat semigroup; here the finite identity is proved directly from the actual response matrix, using no measure limit or spectral theorem. The classical averaging mechanism is not claimed to be new.

## Implementation and build evidence

- \`CylinderJumpForm.lean\`: actual indicator expansion and row sums; \`cl35_jump_energy\`, \`cl35_jump_energy_refines\`, \`cl35_abs_normal_contraction\`, \`cl35_unit_clamp\`.
- \`CylinderImplicitOrder.lean\`: \`cl35_cylinder_mixture\`, \`cl35_implicit_nonnegative\`, \`cl35_implicit_preserves_constants\`, \`cl35_cylinder_multiplier_refines\`, \`cl35_completed_on_cylinders\`.
- \`build.log\` records pinned toolchain, candidate SHA-256, registered targets (G723/G721 reached 506 jobs, then G605), and both candidates built in a separate temporary directory; each exit code is zero. Draft-level rewrite/identifier errors were corrected before the final isolated build. \`axioms.log\` has 22 public declarations, only \`propext\` and \`Quot.sound\`. \`countercheck.log\` records Python's separate exact arithmetic. No full build or integration.

## Result and remaining obligations

Solved as an isolated native candidate. No newly required child. CL-36 already tracks the separate completed Hilbert/form representation and regularity issue; the present finite statements neither require nor settle it. In particular there is no theorem here of autonomous global reduced dynamics, a stochastic process emerging from Response, or a full completed resistance form with bounded point evaluations. Next: independent candidate review and integration under the existing protocol.

## Integration and paper placement

Standalone candidate; no production import or catalogue was edited. Place in P31/P33 after the finite density matrix and named implicit multiplier, before any classical limit. Integrate the two modules only after independent verification and targeted host validation.
