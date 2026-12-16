# CL-36 / P31–P33: actual uniform Ω-sector form and heat in $L^2$

## Statement and scope

Claim `f199aac10b254d3bb495abcad57cce35`; source
`baccc9bf7a1c3fe3db477adff9ce5583cf494822`. Comparison in Lean 4.35.0
and pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Fix one native alphabet `Child q` with finite arity at least two.
Use chronological infinite words and their uniform product probability.
No identification with the whole Ω state space or physical time is made.

Let $P_n$ denote averaging on depth-$n$ cylinders, $D_n=P_{n+1}-P_n$,
and $\lambda_n=(q-1)q^n$ in real coordinates. The constant mode has rate
zero. The result on the realized $L^2$ is the regular closed Dirichlet form
$\sum_n\lambda_n\|D_n f\|_2^2$, with normal contraction and a common
cylinder core. Its nonnegative self-adjoint operator has square-weighted
domain $\sum_n\lambda_n^2\|D_n f\|_2^2<\infty$; its negative is the right
strong generator of the positive, unital, contractive heat semigroup.
The native binary series gives an actual strict example in the form
domain outside the operator domain.

## Reuse and dependencies

The four immutable files from attempt
`3a4d73c2faf94b8d9d710aae2346cd22` are verified by hash and replayed
unchanged. They supply finite native rate, jump-density and cylinder
identities; the scalar heat weights; the abstract diagonal operator;
and the binary exact-cut witness. This attempt discharges the actual
sector representation and functional-analytic remainder instead of
equating an arbitrary diagonal model with the detector or Ω.

`IndexPort.encode/decode`, `SkewGauge5.sumC_real`,
`omegaWordLevelSum_succ_front`, G392 and G398 give the exact finite
pairing, refinement, splitting and mean. G600's
`r165LevelEnergyPair` via `boundary_native_detail_energy` supplies
the native detail rate. `omegaBinaryHaarSeriesDetail_balanced` and
the actual dyadic `eps` values specialize the strict witness. The
old graph/form cut records are retained; the classical graph is the
closure of its actual finite cylinder restriction, not a claim that
every real limit already has a chosen native representative.

## Derivation and countercheck

**Measure and coordinates.** The product measure is over the finite
letter space, not over arbitrary cylinders taken as independent. The
restriction to depth $n$ is measure preserving onto the uniform
$q^n$-point space. The native cons adds the latest letter, so we
recover it from the last chronological coordinate. The bijection,
pairing and refinement are exact. Stone–Weierstrass gives uniform
density of the real cylinder algebra on the compact product, hence
also density in $L^2$ using continuous-function density. There is
no hidden depth-dependent measure conversion.

**Averages and form.** The average is the finite cylinder orthogonal
projection. Testing against its actual cell indicators gives the
normalized cell integral, positivity and preservation of constants.
The native detail splits into the orthogonal complement of the
coarser cylinder space, and the Lean bridge recovers the actual
native mean and energy. Write $w_0=\lambda_0$ and
$w_{n+1}=\lambda_{n+1}-\lambda_n$. The form is first constructed
with coordinates $\sqrt{w_n}(I-P_n)f$ in an actual square-summable
Hilbert family. Coordinate continuity gives a closed graph; its
domain is dense and truncating by the projections converges in
both components of the graph norm. The graph norm on the product
and the usual form norm are equivalent: the maximum of the two
norms bounds the square-root-of-sum-of-squares norm below and that
norm is bounded by $\sqrt{2}$ times the maximum.

A scalar 1-Lipschitz map fixing zero is 1-Lipschitz on $L^2$ and
preserves the finite cylinder spaces. Best approximation by $P_n$
therefore contracts each residual norm. The nonnegative weighted
sum contracts as well, including the clamp to $[0,1]$.
Pythagoras and convergence of the projections express each residual
variance as the tail of detail squares; Tonelli and the exact
telescoping of $w_n$ give the spectral form without a finiteness
assumption beforehand. The matching finite density sum is
$\sum_{n\le k} w_nq^n=(q-1)(q^{2k+1}+1)/(q+1)$; the existing
native result identifies this density. A separate integrated
off-diagonal jump-kernel representation is not used as a premise
for the Markov proof.

**Generator and heat.** Orthogonality gives a closed graph with
constant component zero and detailed image $\lambda_nD_n f$.
The weighted detail series is summable exactly at the claimed
square-weighted domain. Pairing with constant and pure detail
test vectors gives the self-adjoint graph criterion. Polarization
gives the associated bilinear pairing; finite projection pairs
form a graph core and any convergent sequence of certified finite
pairs stays in the graph. For positive time the norm-convergent
positive mixture of the actual averages has total weight one.
On each detail it acts by the exact exponential multiplier.
Finite-cylinder decomposition, totality and contractivity give the
semigroup law and strong continuity, including at zero. Right
difference quotients converge exactly on the graph domain, with
the expected minus sign, by the scalar exponential quotient bound
and dominated summation of the squared detail errors. The adjacent
rates satisfy $\lambda_{n+1}=q\lambda_n$, hence the already proved
scalar transport is $t\mapsto qt$, not a physical clock law.

**Binary strictness.** Use the actual balanced native layer whose
last chronological bit gives the two unit signs. Its $L^2$ norm
is one and its projected grade is exactly $n$. The coefficients
$2^{-n}$ are the native `eps` values. The realized series has
summable form contribution $2^{-n}$ and constant positive
operator contribution $1$, hence it lies outside the generator
domain. This is not inferred just from the positivity of finitely
many cutoff energies.

## Primary sources

A. Bendikov, A. Grigor'yan, C. Pittet and W. Woess,
*Isotropic Markov semigroups on ultra-metric spaces*, Russian Math.
Surveys 69(4), 589–680 (2014), DOI 10.1070/RM2014v069n04ABEH004907,
https://arxiv.org/html/1304.6271 . Checked §§2.1–2.2 (nested
averages), §3.2 and Theorem 3.8 (complete spectrum), and §3.3,
(3.12)–(3.13) and Theorem 3.12 (jump kernel and locally constant
core). Their general theorem does not identify this native
chronological coordinate, the exact finite Ω energy normalization
or the binary witness. The pinned Mathlib construction
`Measure.infinitePi` supplies the product probability; the
specific native equivalence and operator are proved here.

## Implementation and build evidence

The command `bash replay.txt <candidate-path> <isolated-output-path>`
was run at the exact detached source revision above. The combined
targeted Lake dependency build passed (4,380 jobs). The four sealed
modules and all fourteen new isolated modules exited zero, with no
candidate diagnostics. `Check.lean` replayed 180 public declaration
axiom probes: only propext, Quot.sound and Classical.choice were
observed. The old exact control replay passed 794 finite-cylinder
eigen-equations and the constant and convex-average controls. Raw
logs are in `build.log`, `axioms.log` and `dependencies.log`. This
is not full-project CI or independent review.

Main entry points include `nativeCylinderL2_exact_pair`,
`native_average_is_mean`, `native_detail_energy_actual`,
`cylinderL2_dense`, `formGraph_closed`, `formGraph_cylinder_core`,
`sectorFormEnergy_spectral`, `sectorFormEnergy_normal_contraction`,
`generatorGraph_selfAdjointCriterion`, `generatorGraph_associated_iff`,
`generatorGraph_domain`, `finiteGenerator_graph_closure`,
`sectorHeat_semigroup`, `sectorHeat_strong_continuous`,
`generatorGraph_is_heat_derivative`, `heat_derivative_is_generatorGraph`
and `binarySectorWitness_not_generator`.

## Result and remaining obligations

Within the registered fixed uniform sector the comparison carrier,
normal contraction, regularity, generator domain and strong heat
evolution are explicit. The closure/core formulations do not assert
that the native tracked names exhaust the real completion. There
is no implication to a nonuniform sector, whole-Ω reduction,
autonomous irreversible interaction or a physical temperature.
No new necessary mathematical follow-up was identified for this
registered scope.

## Integration and paper placement

D1/D2 boundary comparison for P31–P33. Keep the exact separate
form and operator domains, their actual native normalization and
the conditional-averaging mechanism visible. No production file
or canonical catalogue was changed by this attempt. Independent
verification, integration and paper release remain separate.
