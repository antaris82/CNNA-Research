# Paper G · A clock, a generator and a state on the same observables

**Research supplement 0.3 · 19 December 2026** · [Base manuscript](../README.md) · [Operator types](types/README.md) · [Global proof](GLOBAL.md) · [Replay](joint/README.md)

Source base [8932a48](https://github.com/antaris82/CNNA-Research/commit/8932a488320890b89753a7478fa28312c078131e). The scope below distinguishes unsealed native Lean results, analytical extensions and modeling choices. The supplement concerns G-Q2 through G-Q5 and G-Q8. All fourteen obligations remain open for adoption and independent review.

## What can coexist?

Start with a fixed pin, one admissible outgoing arm and its unweighted shift $S$. Counting each positive step once gives $NX_j=jX_j$. The count is independent of the support certificate and precedes any weighted commutator. On a **binary** arm the new global derivation realizes this count on all observables of the original real R181 quotient, including those that take vectors out of the arm. On its represented complex norm closure the same finite cutoffs integrate to a continuous group. The chosen lowest mode gives a stationary ground state. This constructs a compatible triple. A preferred arm, a physical duration and an unconditional choice among all states remain undetermined.

| Observables | Time and generator | What selects the state? |
|---|---|---|
| Full native real R181 | Any repeated paired-reflection history acts at integer times. Independently, the binary number commutators stabilize on every element. | Two distinct invariant characters and their mixtures miss even nontrivial history motion. The binary derivation admits the lowest-mode state. |
| Adjoint pairs on the finite arm | Positive count, actual shift and weighted ladders, real commutator and parity. | The algebraic ground test at the single operator $S^*$ selects the lowest-mode state uniquely. The same vector gives the unique compatible global state. |
| Complex arm algebra $C^*(I,S)$ | Preservation of $\mathbb C S$ determines the time group up to speed. Its implementing generator is $\omega N$ with fixed bottom phase. | Positive speed gives the unique ground state. The bounded shift cannot be realized on the binary arm by any one element of the global norm algebra. |
| Complex sector algebra $A$ of CL-23 | Binary arm count with constant exterior energy $b$. Every polynomial has an exact finite commutator and finite conjugation formula. A ternary counterexample prevents generalization. | At $\omega>0$, $b=0$ leaves the exterior at zero energy. At $b>0$ the lowest-mode state is the unique **normal** ground state. Every state of the quotient by the compact operators is a ground state for every point-norm continuous flow on $A$. |
| Concrete bicommutant $B(W)$ | The same unitaries act, with strong continuity on vectors. | Normality here concerns this concrete representation. The quotient states on $A$ have no normal extension to $B(W)$. |

The two clocks have different constructions. There is no proof that a particular G716 history advances the binary count flow by one fixed physical duration. The real commutator has the opposite adjoint sign to a star derivation. Complex integration uses the additional scalar $i$. The [operator inventory](types/README.md) explains why type I in the full edge representation, an abelian binary sector and type III comparisons in different GNS representations can coexist.

## Which weights and which scale?

For a pair of shifts with common real weight $u_j$ write $U$ for raising and $L$ for lowering. On the common finite domain the following are equivalent:

$$
[L,U]=rI
\quad\Longleftrightarrow\quad UL=rN
\quad\Longleftrightarrow\quad u_j^2=(j+1)r\ \text{for all }j .
$$

Equivalently the lowering energies $E(LX_n)$ are additive in the index with value $r=u_0^2$ at index one. The first raw edge has energy one. Requiring agreement there **and** additivity fixes $r=1$, and nonnegative gains give $u_j=\sqrt{j+1}$. A concrete realization takes the norm of the sum of the first $j+1$ orthogonal window outputs. Each output is native. Accumulating outputs to determine a coupling remains a choice. Raw unit shifts pass first-edge agreement but fail every scalar bracket. Doubling all prefix gains preserves additivity with $r=4$. Time covariance holds even for the raw shifts. It fixes neither the weighting nor the physical speed.

Keep separate the square gain $r$, the speed $\omega$, the mixture coefficient in CL-196, the per-mode thermal ratio of CL-188 and the signed ratio $h$ below. Different source files use local letters for these independent quantities.

## Signed response and the global measure

The [fixed-arity boundary probability](../../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SectorHeat/SectorMeasure.lean) supplies cylinder masses. [G711](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G711HaarSectorMeasureCompatibility.lean) and [G722](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G722HaarGlobalMeasureObstruction.lean) obstruct specific uniform identifications and mass bounds across arities. Other weighted measures remain possible. A CFS comparison needs a measurable assignment of individual points to signed finite-rank operators on one complex space before pushing forward a measure. A two-plane computed from a pair does not yet supply it.

The actual R249 compressions give two choices for the negative-to-positive eigenvalue ratio $h$. One round gives $h=\lambda$, two give $h=\lambda^2$ with $\lambda=(p-1)/p^3$ at arity $p$. After trace normalization these give opposite strict spectral classes on the same pair at every such arity. The unmodified reflection is traceless. Both modified recipes use native numbers and both require choosing the recipe. A [two-line minimization](cfs/VARIATION.md) with free radii and masses selects equal masses and rank-one points. It does not derive strict mixed signature. Changing the lines gives better competitors. Exact chart transport and spatial refinement require separate tests.

## Adoption and verification

| Task | Primary source | Review target |
|---|---|---|
| CL-190 | [GCountDraft](count/GCountDraft.lean) | [Stabilization, finite responses and factorization](count/README.md) |
| CL-191 | [GGainDraft](gain/GGainDraft.lean) | [Additivity, calibration and rescaling](gain/README.md) |
| CL-192 | [GArmAlgebraDraft](algebra/GArmAlgebraDraft.lean) | [Common adjoint domain](algebra/README.md) |
| CL-193 | [GGeneratorDraft](algebra/GGeneratorDraft.lean) | Count, commutator and positive state |
| CL-194 | [GGroundDraft](algebra/GGroundDraft.lean) | Ground uniqueness from one probe |
| CL-195 | [GParityDraft](parity/GParityDraft.lean) | [Exact real scalar classification](parity/README.md) |
| CL-196 | [GStateSelectionDraft](global/GStateSelectionDraft.lean) | [Two characters, mixture family and spatial selection](global/README.md) |
| CL-197 | [GHistoryTimeDraft](clock/GHistoryTimeDraft.lean) | [Integer action, crossing and correlations](clock/README.md) |
| CL-198 | [GVacuumExtensionDraft](algebra/GVacuumExtensionDraft.lean) | Global compatibility and the swap test |
| CL-199 | [GSignedResponseDraft](cfs/GSignedResponseDraft.lean) | [Discriminant and transport](cfs/README.md) |
| CL-200 | [Variational comparison](cfs/VARIATION.md) | Analytical action and refinement, [exact checks](cfs/controls.py) |
| CL-201 | [Continuous arm time](TIME.md) | Analytical domain, symmetry and frequency |
| CL-202 | [GGlobalClockDraft](binary/GGlobalClockDraft.lean) | [Binary global derivation and ground inequality](binary/README.md) |
| CL-203 | [Global dynamics](GLOBAL.md) | Analytical ground and thermal sectors, [ternary countertest](TERNARY.md) and [type audit](types/README.md) |

Use the [source order](joint/sources.tsv). CL-190 and CL-192 import the CL-185 source. CL-191 imports CL-184, with CL-190 as a comparison only. CL-196 imports CL-182. Reuse shared declarations once. The existing [0.2 dossiers](../README.md#6-adoption-and-evidence) remain independently tracked. An eligible author must reserve the relevant obligation, adopt and seal a candidate under the current workflow before independent candidate review. The comparison notes do not authorize a Mathlib build. No change of production imports, profile release, completed-result status or external review is implied.
