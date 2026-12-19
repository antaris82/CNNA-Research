# Paper H supplement · What the order of construction selects

**Working results, 19 December 2026.** [Original H](../README.md) · [Baseline and 93 earlier tasks](../OPEN.md) · [Source pin](https://github.com/antaris82/CNNA-Research/tree/2361ca5bdaed15169aca0bb09370219620d48826)

A word in Ω carries a direction. Its final vertex, a sequence of projection ranges, an executed sequence of operators and an observed trajectory retain different parts of that direction. We test which choices survive each passage. Four unsealed native drafts accompany the arguments. New Hilbert space limits, transport formulas, optimization and selector classifications are analytical.

## 1. What is selected?

| Data retained | Consequence | Missing step |
|---|---|---|
| First completed directed coupling, skew contraction and pair-shift stationarity | The paired $J$ is unique on the whole pair space | Derive the same stationarity for a proposed physical evolution on other sectors |
| A fixed two-outcome read and a fixed prepared mode inside expanding anchors | Its weights stay fixed. A new orthogonal component realizes precisely the initial compression defect | Explain a change in outcome eligibility if an event is claimed |
| Base read, signed relation and continuity of the older unit under the successor map | The chart transport is forced eventually among real isometries of the active planes | Show the native process actually executes this transfer |
| One doubled word per successor, with the transported chart | For arities $N$ through $M$ the phase magnitude is $4\log((M+1)/N)+O(1/N)$ before winding | Identify the physical clock, its unit, spatial translations and quantum representation |
| Same word and order, retaining the ambient vector | The late product is within $O(N^{-1/2})$ of identity in operator norm uniformly in $M$ | Determine which physical records follow a moving chart |
| Ordered register writes with a resolved intermediate step | The first occupied register depends on order. The complete writer is insensitive to their exchange | A physical mechanism that preserves one event while controlling the competitor and its energy |

### A test for intrinsic selection

First state which transitions are required. If two constructions have identical retained data, an intrinsic result on those data must agree for them. If a necessary witness is a path quantity, keep it in the state description and test its stability under the allowed refinements. A preferred orientation is meaningful even when time duration or outcome selection remains open.

The [signed birth test](SIGN.md) propagates **one** oriented response element to every pair. A purely quadratic score cannot do this. The [refinement test](REFINEMENT.md) shows that exact invariance of all sector projections would trivialize a continuous common observable evolution. Compatible transport is more selective. The [transport proof](TRANSPORT.md) reconstructs the existing chart map using finite response expressions, derives its uniqueness under stated criteria, and implements its restriction by two orthogonal reflections in the generated algebra. Perturbing its angle by only $\gamma/p$ per successor can change even the sign of the clock. The numerical size of a per-stage error alone is insufficient.

### Which time is present?

[Successive arities](CLOCK.md) compares following both coordinates with holding the original carrier fixed. The resulting logarithmic phase uses one application per new arity and the native chord. By contrast counting approximately $\kappa\sqrt p$ applications before each next arity gives an irreversible semigroup on fixed probes in a weak limit. Its rate depends on that additional schedule. A third experiment at a single growing arity exhibits apparent mixing with complete return. Thus the existence of a direction of construction is compatible with reversible and irreversible observable limits.

The relation to [the earlier shell experiments](../SPECTRUM.md) is precise. They varied the embedding and spectrum assignment of growing windows. Here we retain a native label through consecutive arities. We obtain a calibrated internal time on the transported observations, conditional on their actual transfer. A common Lorentz time would require the same rule to generate a covariant family of translations with future spectrum. The current comparison provides neither spatial momentum nor the required local vacuum. The earlier [opposite-boost test](../POINCARE.md) still applies to an exactly retained norm eigenobservable.

### Does the first read solve the measurement problem?

[The two-write experiment](EVENT.md) resolves a single prescribed intermediate step. On an actual coherent bank one lane is occupied first, while both remain occupied after the complete interaction. The corresponding read cannot be recovered as a function of the final vector for both serializations. Ordered weights do admit deterministic rules. Commutation with all consecutive mergers gives quantile rules. Fresh conditional restart reduces them to the two endpoints. Irrevocability under later appends chooses the first supported lane. These are separate hypotheses. Identically repeating a fixed order on the same weights then gives the same answer every time.

A useful falsification experiment keeps the preparation and complete response fixed, resolves both legal orders, and asks whether any native read still distinguishes them after the two writes. The current writer fails this test on the final vector. A successful modification needs a memory changed by the first interaction **before** the second can write. It must distinguish order in a surviving observable, inhibit the second eligible event, track any displaced energy in the full carrier, and account for repeat frequencies. The logic of zero support and the use of certified finite inequalities remain subject to [the earlier logic tests](../LOGIC.md). A prescribed stopping instruction alone would impose the outcome criterion.

## 2. Adoption and evidence

| New open task | Source and scope | Review alongside |
|---|---|---|
| CL-211 | [SignRigidityDraft.lean](SignRigidityDraft.lean) · [order and orientation](SIGN.md). First completed coupling and pair-shift rigidity | CL-204, CL-209 |
| CL-212 | [RefinementOrderDraft.lean](RefinementOrderDraft.lean) · [observable and state tests](REFINEMENT.md). Successive orthogonality, stable first reading and exact transfer of variance | CL-23, CL-98, CL-210 |
| CL-213 | [EdgeOrderDraft.lean](EdgeOrderDraft.lean) · [clock](CLOCK.md) · [transport](TRANSPORT.md). Two edge coefficients and two zero or sign checks in Lean. Independently check the products, limits and implementation arguments | CL-209, CL-211, CL-212 |
| CL-214 | [EventOrderDraft.lean](EventOrderDraft.lean) · [ordered records](EVENT.md). Operator commutation, intermediate energies and permanent records. Check the additional selector assumptions separately | CL-104, CL-109, CL-115, CL-120, CL-123 |

The four additions leave earlier records intact. Including the seven initial H tasks there are now 218 CL entries, 114 closed, 102 open and two partial. The additional open CR is separate. Consult the current canonical queue before reserving work. Adoption, sealing, independent candidate review and manuscript release remain separate.

The [joint Lean replay](joint/README.md) covers these four files. Three finite controls use Python 3 with assertions enabled. [clock_order_control.py](clock_order_control.py) checks 180 exact ordered updates by two calculations. [event_control.py](event_control.py) tests packet coordinates, contiguous mergers and restart. [transport_control.py](transport_control.py) numerically checks the two reflections in a four-coordinate Gram realization at 72 decimal digits. The finite controls certify no continuum assertion.
