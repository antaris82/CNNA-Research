# Paper H · Which constructions survive a change of scale?

**Working manuscript, 19 December 2026.** This paper asks whether finite response operations can determine common clocks, physical spacetime translations and classical observations. The source revision is [b958a99](https://github.com/antaris82/CNNA-Research/tree/b958a992e8235a604a8268c74121b111e19ee896). The five native drafts are unsealed. The analytical comparisons and proposed evolution law have no formal certification. No result here carries independent candidate acceptance, paper release or external peer review.

**Main finding.** A single finite history can run many internal clocks. With a specified assignment of arities its action on selected modes approximates a rescaled O6 count uniformly on bounded time intervals. The error is $O_T(1/n)$ on the whole growing window. The same count spectrum admits inequivalent positive-energy spacetime limits. A classical oscillator can also be constructed from finite matrices, once one specifies how the observations change with scale. The choices that distinguish these limits remain an outstanding physical question.

[Method and origins](ORIGINS.md) · [Finite clocks and semiclassical limits](LIMITS.md) · [Series-wide obligations](OPEN.md) · [Full list at the source revision](OPEN.tsv) · [Replay](joint/README.md)

**Subsequent work.** [Construction order and selection, CL-211–214](order/README.md) examines a signed first coupling, the transfer of variance, successive arities on one edge and two actual register writes. The counts in §3 below describe the initial H registration. The supplement gives the updated totals.

[Regional dynamics on Ω, CL-215–220](local_global/README.md) gives the extension tests, the limits of prediction from one regional read, a classification of closed sampling intervals for the admitted star and the logical cost of compatible detector histories.

[Resonant stars and common clocks, CL-221–226](selection/README.md) tests the two linked resonances on one carrier, the stable mean, the ternary simplex comparison and the strong limit of later operations.

[Recurrent views and time, CL-227–234](reactivation/README.md) proves two-read prediction for either fixed individual turn and tests which strong limits could yield a divisible time law. See [arbitrary powers](reactivation/POWER.md) and [carried histories](reactivation/LIMIT.md).

[Frustration of overlapping responses, CL-235–240](frustration/README.md) tests whether common regional readings exist and whether their mismatch determines switching. See [the global obstruction](frustration/GLOBAL.md) and [conditional alternation](frustration/SCHUR.md).

[Transport of the signed discrepancy, CL-241–246](transport/README.md) compares [paired clocks](transport/JOINT.md), [controlled continuous rotations](transport/MIX.md) and [microscopic sampling](transport/MICRO.md).

[Ordered passages and carried response, CL-247–252](passages/README.md) separates [equal endpoints](passages/SWAPS.md) from [common time](passages/TAIL.md), with [state-dependent waiting](passages/RELATIVE.md) and [variance under refinement](passages/SCALE.md).

[Coupled responses, CL-253–259](coupling/README.md) compares [decisions and executed blocks](coupling/FIRING.md), [detector access](coupling/DETECTOR.md) and [limits on connected regions](coupling/CONNECTED.md).

[Three-site dynamics, CL-260–267](triple/README.md) tests [memory](triple/RULE.md), [the number of cycles](triple/CALIBRATION.md), [overlapping evolution](triple/GLOBAL_TIME.md) and [regional measurements](triple/LOCALITY.md).

[Marks before registration and clock refinement, CL-268–282](../OMEGA_RESEARCH.md) connects [pre-contact interference](../PAPER_E/pre_detection/README.md), [exterior returns and clock limits](omega_time/README.md) and [observable regimes](omega_regime/README.md). The ten Lean drafts are unsealed.

[Relative clocks, motion and measurement, CL-283–294](relational_motion/README.md) connects reversible transport, external input, phase response and finite packet corrections. These sources are unsealed research drafts.

[Autonomous collisions and moving clocks, CL-295–299](autonomous_collision/README.md) examines donor work, recoil, relative scattering, the spectral obstruction and running comparison paths. Eight unsealed Lean studies extend CL-289–294.

[Terminal energies and finite decisions](terminal_energy/OVERVIEW.md) links CL-283–286, CL-288 and CL-295 across B, D2, E, F and H. It gives the attainable score differences, a finite majority criterion, sharp incoming budgets and a comparison of native phase references. The accompanying studies are unsealed author evidence.

[One source, changing cuts and protected scores](single_omega/README.md) connects the native six-arm dynamics, finite inlet projections and the integrated CL-288 decision. It includes a sharp transport counterexample and the [earlier selection calculations](selection_bounds/README.md). These are unsealed studies.

[Output projections and the depth threshold](born_reduction/README.md) derives the native Euler clock, separates weak and strong convergence of the two-sided compression and tests finite counts against energy weights on a fixed Ω-state. It also compares outputs at the same pulse index and proves the sharp 2/5 inlet cost for the oriented adjacent reference. The proofs are unsealed author studies.

## 1. Method and origin of the question

The [September spin-closure hypothesis](ORIGINS.md) asks how a fixed local model could support jointly determined states and transports. Its Euclidean dimension, local symmetry and compatibility assumptions matter. The earlier conditional construction cannot serve as evidence that the Ω response derives those inputs. The programme in [the series plan](../../../PAPER_PLAN.md) allows a different test. Start with a construction and require that each proposed use preserve its stated relations under actual composition.

For each bridge we identify the carrier and scalar system, the domain, the preparation, the operations, the observations and the equivalence relation. We then vary a datum while holding the others fixed. An invariant can justify transporting a result. Two inequivalent continuations reveal which additional information a stronger claim would need. A failed use can leave a valid and useful construction at the previous level. In particular a Lean theorem establishes its quantified statement. Its hypotheses, physical interpretation, classical comparison and experimental relevance each need their own evidence.

The [logic comparison](LOGIC.md) applies this method to the passage from finite readings to infinite names. Uniform estimates on any prescribed time window can coexist with a delayed discrepancy of maximal size. Universal decisions on real-valued differences have stronger logical requirements than an explicit error modulus for a given schedule.

## 2. Space, time and gravity as tests

**Space.** [The observer Green distance](../../../GlobalOmega/FreeResponse/Rootless_Global/G212ObserverGreenMetric.lean) recovers a tree distance. [Paper G](../PAPER_G/README.md) tests regional inclusion through algebra inclusion and exhibits limitations of commutation as a separation criterion. A spacetime interpretation needs an independently constructed localization map, spatial translations and an invariant causal relation. Neither a shell of chosen dimension nor internal Clifford coordinates derive the number of spatial dimensions.

**Time.** A marked rotation axis, a signed infinitesimal boost, a generator of a one-parameter automorphism group and a time component of a covariant four-momentum have different defining tests. In the [spin comparison](spin/README.md) we derive a positive branch on the supplied flat Weyl module. Its identification with the Ω evolution is open. The [Lorentz comparison](lie/README.md) gives an explicit binary boost that fails to commute with the count. Noncommutation is allowed by covariance. The decisive obstruction to exact Minkowski time is instead [the pair of opposite boosts](POINCARE.md), which excludes every nonconstant precompact time orbit under the stated continuity assumptions.

[The joint limit](LIMITS.md) separates the [rational plane and moving histories](CLOCKS.md), [spectral measures and positive-energy shell limits](SPECTRUM.md), [original cuts and sphere](CUTS.md) and [classical phase plane](OSCILLATOR.md). It specifies which generator is positive in each comparison. A nontrivial local vacuum theory still fails the fixed-representation test of [POINCARE §4](POINCARE.md) under its assumptions. An alternative limit must explain which observables and excitations survive.

**Gravity.** The [marking rectangle](rectangle/README.md) gives two inequivalent ambient extensions of one witnessed loop. They agree on the marked plane. That freedom cannot count as state feedback. In [a separate finite experiment](feedback/README.md) one proposed covariant law evolves both states and links. Equal initial norms and equal mismatch on every edge can yield different loop traces, and changing the link dynamics changes the subsequent state speed. The law and its coefficients are supplied. Deriving it, identifying loops with shrinking spacetime regions and demonstrating a common geometry for clocks and gravitational observations remain open.

## 3. Consolidation and adoption

The [series audit](OPEN.md) partitions **93** unfinished CL entries at the source revision into 13 review groups. It covers F0, its addendum, A, B, C, D1, D2, E, F, G, Z and legacy work. [OPEN.tsv](OPEN.tsv) retains all 93 identifiers and their source locators. The following additions are kept separate so the historical census is reproducible.

| Task | Entry point | Independent test |
|---|---|---|
| CL-204 | [Spin](spin/README.md) · [Lean](spin/HSpinClockDraft.lean) | Distinguish the visible fixed axis, lifted commutant and frequency split on the chosen Clifford module. |
| CL-205 | [Lie algebra](lie/README.md) · [generator pair](lie/HLorentzClockDraft.lean) · [arm](lie/HArmBoostDraft.lean) | Check signed and positive forms, both frame realizations and clock compression. |
| CL-206 | [Rectangle](rectangle/README.md) · [Lean](rectangle/HRectangleDraft.lean) | Keep the path fixed and compare both extensions under unrestricted isometric conjugacy. |
| CL-207 | [Poincaré action](POINCARE.md) | Verify the boost bound, actual block decomposition, approximation topology and locality assumptions. |
| CL-208 | [Feedback](feedback/README.md) · [Lean](feedback/HFeedbackDraft.lean) | Separate the native first variation from the proposed ODE, its gauge tests and its physical motivation. |
| CL-209 | [Common time](LIMITS.md) · [logic](LOGIC.md) · [histories](CLOCKS.md) · [spectrum](SPECTRUM.md) | Check the growing-window comparison, sign selection, escaping modes and inequivalent shell limits. |
| CL-210 | [Classical limit](LIMITS.md) · [cuts](CUTS.md) · [O6](OSCILLATOR.md) | Check the lower bound, corner units, norm and bracket limits, state convergence and choice of scaled readouts. |

With this registration the CL total is **214**, comprising 114 closed, 98 open and two partial. A separate open CR remains outside the 100 unfinished CL entries. The profile totals stay at 84 released, 54 awaiting paper reassessment and 16 awaiting review. Only P144 → CL-174 is an explicit outstanding profile link at the source revision. Begin with that binding and reuse its outlet analysis for the state and clock tests. Keep the two evaluations distinct.

For review, carry the same probes through three comparisons. First join the Arm, Outlet and Extension groups to CL-204, CL-205 and CL-209 on a specified common domain. Then test CL-207 and CL-210 against Cones, Kernels, Sampling and Causal on those very observations. Finally use the retained state and transport data to test CL-206 and CL-208 with the Control and Retention groups. This order proposes shared work. It changes no review decision or dependency in the database.

Use the current canonical queue before reserving work. A draft must be adopted under its task, scoped and sealed before independent candidate review. An analytical argument needs its own assessment even if it quotes a checked declaration. The [joint replay](joint/README.md) covers 24 native G/H drafts. It leaves the host baseline untouched.
