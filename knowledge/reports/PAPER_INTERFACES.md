# Where each construction enters the paper series

Editorial proposal for [PAPER_PLAN.md](../../PAPER_PLAN.md), 19 December 2026. The inventory below is pinned to `fcfa0ab7754f898dc3fe22afba1829be82636fbe`, before the new profile proposals. Later workflow events determine current status. The only manuscript numbering used here belongs to the pinned Foundation texts. Other references are working locators in the source and catalogue. Selection for publication remains a separate decision.

[Research supplement of 21 December 2026](OMEGA_RESEARCH.md) maps CL-268–282 to B, D2, E and H with specific dependencies across A–H. These open targets and unsealed sources are separate from the pinned inventory and paper releases.

[Relational clocks and motion](PAPER_H/relational_motion/README.md) maps CL-283–294 to B, D2, E, F and H with interfaces across A–H. The open tasks and proof drafts are separate from paper releases.

[Contact, recoil and clocks](PAPER_H/autonomous_collision/README.md) maps CL-295–299 to D2, F and H with interfaces across A–H. The five questions remain open for independent work.

[Terminal energies and finite decisions](PAPER_H/terminal_energy/OVERVIEW.md) links CL-283–286, CL-288 and CL-295 across B, D2, E, F and H. It gives the attainable score differences, a finite majority criterion, sharp incoming budgets and a comparison of native phase references. The accompanying studies are unsealed author evidence.

[R2 manuscript review and proposed placements, 29 December 2026](R2_REVIEW_20261229/README.md) compares `0ce7e266` through `d78726ea`, with separate sources for A, D1 and E. Its [91 editorial assignments](R2_REVIEW_20261229/routes.tsv) have a read-only catalogue join and source tests. The original snapshots below retain their own dates and review status.

## Reading any one paper

Give each mathematical construction one home. At the first use of a result elsewhere, put the following in a short paragraph near the argument.

1. Name the object, its domain, the pin or normalization, and any supplied data.
2. State the one identity, estimate or equivalence needed here, with every hypothesis used in this application.
3. Cite its home once, down to a theorem or equation and version. Give the local specialization. Use the local symbol thereafter.

A reader can check the calculation on this page. The source paper is needed to audit the construction. Use a single preliminary paragraph for several sections that share exactly the same data. Keep a hypothesis beside a result if removing it would change a quantifier, a carrier or the meaning of observation. Give the proof of a new comparison map in the first paper that needs it. Store the declaration and revision crosswalk in Z. Never insert an invented theorem number for an unwritten manuscript.

The order of mathematical use is **F0 and its separately cited addendum → A → B, D1 and C → D2 → E → F → G**. B, C and D1 each start from A. A specific application in C that needs D1's static energy must import just that value. An application of B's choice or limit theorems must list the extra data even if the primary paper normally works with named representatives. GF threads through these papers. Z indexes all of them. This is a proposed order of exposition, independent of file imports and of the order in which the papers are written.

## F0 and F0-A1 are distinct references

Use the [frozen F0 manuscript](https://github.com/antaris82/b-ary_tree/blob/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper/main.pdf) of 15 October 2026. Equation numbers below were checked against this version. Use the [F0-A1 source](https://github.com/antaris82/b-ary_tree/blob/55c20a5ea67ab01479cbf6045492583647185cad/Topics/Foundation/paper/addendum/F0_ADDENDUM_2026-12.tex) for the later results. The latter was the head of [open PR 1](https://github.com/antaris82/b-ary_tree/pull/1) at inspection. The addendum's §2 records correspondence and §4 limits reproducibility of the continued source. Its theorems do not acquire the date, build or evidence of the original manuscript.

| Use | Cite once | Keep local |
|---|---|---|
| A, finite addresses | F0 §3.1, Props. 3.1 and 4.1, Eq. (1), §§5–6 | Child letters are prepended. Path sum equals depth. Name the unary count and signed difference carriers. Keep an actual address whenever order matters. |
| A, B and D1, scalar transport | F0 Eqs. (2)–(8), Thm. 8.1 and Cor. 8.2 | Use the ordered-field identification. Each alphabet in the arity comparison has two specified distinct letters. Equality of scalar values does not recover an address or equate child spaces. |
| A and C, finite child coordinates | F0 Thms. 9.3–9.5, Eq. (9), Thm. 10.2 | In positive finite arity over the specified characteristic-zero field keep the constant and zero-sum projections and the bilinear splitting. Zero padding does not preserve the longitudinal family. Positivity on a new energy carrier needs its own argument. |
| B, E and F, real inequalities and limits | F0 Eq. (10), Prop. 13.3, Thm. 13.4, Eqs. (12)–(14), Thms. 14.1–14.2 | Record any modulus, tracking or supremum data actually supplied. Invert an apart real. Distinguish negated equality from apartness. |
| B, logical costs | F0 Eq. (15), Thm. 15.1 and Prop. 15.2. F0-A1 Thms. 3.1 and 3.4, labels `A1:thm:lub` and `A1:thm:supdata` | On the two-point predicate set, existence of a least upper bound is equivalent to ¬P ∨ ¬¬P. Inhabitation of the approximation data is equivalent to P ∨ ¬P. Neither propositional existence supplies a program to decide arbitrary P. |
| A and B, boundary and symmetry | F0 Prop. 11.1 and §12.2. F0-A1 Thms. 3.6–3.8, labels `A1:thm:rays`, `A1:thm:aut`, `A1:thm:counts` | A separating cylinder uses a witnessed difference. With decidable equality and two distinct letters, the universal ray principles for extracting a difference from inequality, deciding equality, and equality or witnessed difference correspond to MP, WLPO and LPO respectively. Letterwise permutations classify the concatenation-preserving automorphisms. The subtree counterexample in 3.7(4) needs decidable equality. A depth count n is realized iff n = 0 or the alphabet is propositionally inhabited. |

**Example for A.** “We use the unary counts and normalized differences of F0 §§5–6. Our outward step raises the signed height by one. With F0's prepending convention, following a word w and then a word t is descent along t ++ w.” The last two assertions belong to A. They are `omegaHeight_step` and `omega_descend_comp` in [PrimitiveOmegaCore](../../GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean).

## A through G, by mathematical object

### A · Rootless geometry and the response interface

Start with the three roles of a list in P76–P78 and P120. A finite address remembers the letters. Its count forgets them. The rootless carrier has a signed spine and off-axis words attached to it. `WordOmega` in [OmegaTree](../../Foundation/Tree/TreeFoundation/OmegaTree.lean), finite `Node b axis` and countably branching `OmegaNode axis` in PrimitiveOmegaCore have different types. In the latter the side constructor needs a label different from the chosen axis. The axis is a coordinate choice. Name `omegaNode` when transporting from the finite carrier. Do not recover a global origin from the coordinate zero.

Introduce the local star and its center, listed children, boundary values, energy and leaf output here. Work one exact example in each direction.

* [P111](../../GlobalOmega/FreeResponse/Rootless_Global/G28TwoForwardIndependentUniqueness.lean) fixes rational boundary data at the ends v,z of two consecutive forward edges. The unique free response has midpoint value and energy (g(v)−g(z))²/2.
* [P110](../../Interfaces/LocalGlobalBridge/LocalGlobalBridge/G35PfullProjectionComparison.lean) compares the leaf action of Pfull on four injectively chosen sibling labels with the intrinsic leaf projection. The four outputs sum to zero. A zero output vector forces all four input values to equal their mean. The comparison does not extend the matrix to all global directions.
* [P117](../../GlobalOmega/FreeResponse/Rootless_Global/G202ManyRegionGluing.lean) supplies compatible finite gluing and the interface balance criterion. [P07](../../Interfaces/LocalGlobalBridge/Rootless_Global/G741LabelledDtNReconstruction.lean) is the home of the labelled recovery statement. With decidable label equality, an anchor in a duplicate-free list and two injective placements, equality of all listed labelled DtN entries is equivalent to agreement of all listed terminal distances. D1 develops recovery and perturbation after this result.

Give the named completion at a fixed pin, the pairing, energy, response iterate and regional projection a single notation. Retain the supplied approximation data. B studies when such data can be obtained. In [P56](../../PHASE_III/Phase3_0001/Reduction.lean) use the actual response U with its two indices fixed and a self-adjoint idempotent R. Write Tₙ = R Uⁿ R. The memory law is Tₘ₊ₙx − TₘTₙx = R Uᵐ(I−R) Uⁿ R x. P79 supplies reversible words. Leave packet interpretation and logical record decisions to E, even where A's catalogue records also cite those examples.

### B · Which data can be obtained

State only the scalar facts used from F0. [P09](../../Interfaces/LocalGlobalBridge/Rootless_Global/G311FirstHitCertificateEquivalence.lean) gives, for each Boolean stream p, inhabitation of its first-hit cut certificate iff some entry is true or every entry is false. Quantification over all p is the logical step. [P43](../../Interfaces/LocalGlobalBridge/ConsolidatedR53/PinnedCompletionExactStrength.lean) separates scalar completeness from coherent assembly of edge limits at a pin. [P119](../../Interfaces/LocalGlobalBridge/ConsolidatedR65/ChoiceTailEnergy.lean) retains `TreeR.ChoiceNN` in its tail/energy-limit equivalence. Track edge names, moduli, precision and uniformity separately. B proves the generic decision and finite-search results. E supplies the actual record predicates to which they apply. This keeps the detector out of the premises of the logic paper.

### C · Local algebra, histories and generated symmetry

Reuse A's specified star, including the center when required. For [P83](../../LocalStars/Algebra/LocalStar/ResponseFullLieTransport.lean) distinguish the transported multiplication via ΦZ from raw compression. For [P137](../../LocalStars/Algebra/LocalStar/ResponsePLieGeneral.lean) use the row-zero hypothesis in the commutator formula. Two outer products measure the compression defect. A generated Lie carrier, a group of words, its closure, and an action on a physical state space are separate assertions. Introduce covariance, relative phase and invariant mode algebras here. D2 and F need the action, its admitted modes and the invariant, without repeating the generator classification.

### D1 · Static response, Green geometry and spectrum

Use P07 once at the beginning of the inverse section. P26 supplies the reconstruction chain. [P127](../../PHASE_III/Phase3_0212/DtNPerturbation.lean) needs the supplied noisy left inverse, a duplicate-free nonanchor list R, injective labelling, depth bound D, nonnegative entry error ε and |R|²Dε(2D+1) < 1. Each recovered overlap is strictly within 1/2 of its integer count, uniquely specifying that count. This does not furnish the inverse. [P138](../../PHASE_III/Phase3_0212/TripodIsospectral.lean) contrasts the two labelled triples (5,5,8) and (4,7,7) with matching DtN spectral certificates. The six orthogonality equalities there are scalar arithmetic checks.

Introduce the finite hull, Green columns, cut flux, path overlap and actual sibling chart here. For [P108](../../Interfaces/LocalGlobalBridge/Rootless_Global/G451HaarBlockDtNBridge.lean), the balanced block at q=b+2 has limiting sector current coefficient 1−1/q. Keep the finite energy test and the convergence statement separate. D2 can use the prescribed modal data. E uses the sibling chart and its frame ledger. Keep distinct the diagonal level count, a particular zeta sum and any analytic continuation.

### D2 · Evolution and transport

State which operation is iterated, and on which completion. [P107](../../PHASE_III/Phase3_0095/ShellWaveTransport.lean) matches source and target wave steps in the specified transport chart exactly when kr=ls under the nonzero target-root and nonzero source-energy hypotheses. Changing a rate while holding the step fixed can change the result. For [CL-104](../../PHASE_III/Phase3_0212/CL104Outlet.lean), state the outgoing preparation before using a no-return law. `cl104_incoming_counterexample` has zero initial cut read and nonzero next read. Compare final observation with repeated compression using [CL104TwoTick](../../PHASE_III/Phase3_0212/CL104TwoTick.lean). Give comparisons with Markov semigroups, continuum dynamics or thermal states their own domain, scaling and convergence hypotheses. Put the O6 base here before any proposed port experiment.

### E · What was registered and what can still react

**Example for E.** “At the fixed pin use A's observed iterate Tₙ. By A's memory identity (P56), its deviation from composition is exactly the return of the discarded component. Thus the following preparation restriction concerns the discarded state as well as today's read.” Then prove the local restriction. [P57](../../PHASE_III/Phase3_0160/GenesisRegionalReduction.lean) distinguishes a present snapshot from the future-read quotient. [P112](../../PHASE_III/Phase3_0134/RegionalGNS.lean) exhibits equal regional vector states that one common transport and observable subsequently distinguish.

Define the source, age, pulled records, protected reserve, intervention, effect and exclusive event here. Reuse [the E chain](PAPER_E_ENERGY_WEIGHTED_CHANNELS.md) for the selection questions. [P133](../../PHASE_III/Phase3_0212/PhaseInstrument.lean) accounts for three branches. A complete energy budget alone does not choose a branch. Keep the actual register test, candidate feedback, common residual, competition and protection in E. Cite B for the decision principle and D2 for the outlet. End with a pair of labelled energies and the hypotheses under which they are available. F needs no new detector construction.

### F · Phase, time, identity and counts

Start with a trace indexed by a specified clock. State what is fresh at tick n, what persists from older ticks, and which observation or equivalence relation identifies one event. Use P86 for temporal ambiguity. Treat P88's proposed stationary contrast only at its actual review status. The [P48 counting result](../../PHASE_III/Phase3_0183/GenesisDRPCountBridge.lean) requires nonnegative input, sufficient fuel and the stated residual bounds. Unit drainage and a finite balance count supplied increments. They do not generate those increments. The [joint-residual examples](../../PHASE_III/Phase3_0206/GenesisDRPResidualCoupling.lean) distinguish marginal lists from a joint control.

**Example for F.** “For the specified arity-zero lateral site and E's protected feeder state, use E's two register energies E_L = (x+y)²/2 and E_R = (x−y)²/2, in false/true order (`c109_feeder_register_energies`). In the adjacent axis experiment both stay apart from zero at each finite iterate (`c109_axis_fed_records_both_lit`). We now fix an observation clock and ask which traces count as one event.” Keep the feeder's storage index separate from the response iterate. Any threshold, reset, free phase distribution, fresh trial assumption or averaging law is extra input until derived. A conditional calculation of counts or weights leaves the actual event process unresolved.

### G · Which structures coexist on the same carrier?

[Paper G](PAPER_G/README.md) uses A for the geometry, B for the scope of limits, C for algebraic actions, D1 for modes and multiplicities, D2 for dynamics and E/F for records and clocks. G tests the maps connecting these data to specified QFT requirements. A restriction to one arm can erase an observable difference seen by a global state. Two autocorrelations sharing a coefficient can give different outcomes on the same reflected test. Give the domain and clock at each comparison. CL-181–189 are separate from the historical profile census below.

## The E/F bridge and GF

Use the [workflow index](EF_WORKFLOW_2026-12-19/README.md) for the actual submissions, the [profile list](EF_WORKFLOW_2026-12-19/PROFILES.md) for exact claims and the [integration index](EF_WORKFLOW_2026-12-19/INTEGRATED_ANCHORS.tsv) for source locations. The following table routes those claims. A row is neither blanket acceptance of a report nor permission to reuse a stronger statement from its draft.

| Source → proposed profile | Home | What the next paper may use within the exact scope |
|---|---|---|
| CL-99 → P139 | D1 | The scaled residual on the listed sibling chart, with the proper-list kernel and the full-enumeration exception. E reuses the same step. |
| CL-100 → P140 | E | The power formula for repeated scaled compression and the proper-list fixed contrast. A single final read requires a different calculation. |
| CL-101 → P141 | B | The first-hit diagonal gap tests, prefix obstruction and finite search given a positive bound. |
| CL-102 → P142 | D1 | The orthogonal energy accounting for removal of a specified balanced read. E has to supply the writer. |
| CL-103 → P143 | D1 | The sibling frame resolution and energy ledger. Check the normalization before comparing channels. |
| CL-104 → P144 | D2 | The prepared outlet orbit, emitted tail and incoming counterexample. No general autonomous update. |
| CL-105 → P145 | E | Full-list positive singleton support is obstructed for the actual weights. A finite decoder with a margin is a separate result. |
| CL-106 → P146 | C | Relative cross coordinates under a common adjacent rotation at the same tick. |
| CL-107 → P147 | D2 | Sibling word action with the supplied square-root parameter and the separately stated finite window. F chooses the observation schedule. |
| CL-108 → P148 | E | Unit diagonal and nonzero off-diagonal Gram entries. The two-sign coordinate contrast needs a separate map to an actual detector. |
| CL-109 → P149 | E | The specified finite axis-fed two-register witness. F may consume this trace without assigning it exclusive events. |
| CL-110 / GF1 → P150 | D1 | Finite Green pairing by cut flux. Nonzero dipole drop on exactly the path for m ≠ 0, path energy m²d for any m and register distance two. |
| CL-111 / GF2 → P151 | E | The pulled contrast has opposite pairings and is tangent at the specified source. Its scalar d is supplied. |
| CL-112 / GF3 → P152 | D2 | Entry multipliers c raised to the computed distance compose and preserve the finite diagonal sum. The two single-cut formulas leave the choice of instrument open. |
| CL-113 / GF4 → P153 | D1 | The one-edge correction uses the supplied weight r. The weighted four-point result uses r > 0. |
| CL-114 / GF5 → P154 | D2 | The binary Ritz tangent and strict rate comparison for two normalized pairs under the stated strict inequalities. |

The [GF programme](GEOMETRIC_FEEDBACK_CANDIDATES/2026-12-14/REPORT.md) is a set of questions spanning several carriers. In GF1 the register **vertices** enter a rational potential difference. In GF2 the records are **vectors** in a named completion. Transferring the GF1 cost to the coefficient of GF2 would require a map assigning the source profiles and a justification of that coefficient. In GF3 the diagonal is that of an arbitrary entry function. P148 precludes silently treating the sibling vectors as orthogonal labels. A change of source at fixed Green operator also differs from changing the resistance in GF4. A normalized filter in GF5 requires the normalization as an input. These distinctions keep the questions of feedback dynamics, physical mass, spacetime geometry and exclusive selection open.

### Route the remaining research by the statement it needs to establish

The ranges below refer to **CL numbers**, independent of P numbers. The same proof may serve a second paper by citation. Keep the following divisions when an archive folder combines several topics.

| Home | CL numbers | Scope and local reuse |
|---|---|---|
| B | 177 | Prove the scalar support/decision criterion for the stipulated limiting pair. E must identify that pair using 176. |
| C | 150–153, 155 | Mode algebra and invariant subspaces. Export only the specified block identities. |
| D2 | 143–144, 154, 174–175, 180 | O6 base, open extension and conditional thermal comparisons. The shared scalar split/discharge identities used by multiple experiments belong with the outlet analysis. |
| E | 115–119, 123, 126, 134–140, 147–148, 156, 158–171, 173, 176, 178 | Preparation, read schedules, competition, intervention, response, protection and return. Distinguish an imposed protocol from one autonomous map. |
| F | 120–122, 124–125, 127–133, 141–142, 145–146, 149, 157, 172, 179 | Phase, identity, residual trace, count, timing, sampling and finite budget. State what survives a change of clock or of aggregation. |

**Avoid circular references.** When two drafts depend on each other, split the statements at the common object. Use the scalar helpers in CL-129 and the bare split in CL-130 with D2's outlet, before E applies them. E states the extinction result of CL-147 on its specified experiment. The comparison with a particular CL-145 control comes later in F. Put any E-dependent application of D2's model, including the fixed protocol in CL-180, after the base D2 result and outside the hypotheses imported into E. Similarly the abstract test of CL-177 takes the limiting pair as data. It cannot certify the convergence claimed in CL-176. These are editorial decompositions of research targets. Their implementation and review remain governed by the Change List.

For example, the [Dot drafts](EF_D2_BRIDGE/2026-12-19/README.md) start a sampling problem with the imbalance 2xy from E's false-minus-true energies. F can proceed directly to the chosen schedule. A bound for the weighted sum of that imbalance must retain its endpoint terms and variations of the weights. It does not imply a bound for unweighted event frequencies. Distinguish this E/F bridge from the Lean comparison package. The [CL-95 bridge import](../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SiblingBeat/ActualSiblingList.lean) forwards [one native implementation](../../PHASE_III/Phase3_0212/CL95ActualSiblingList.lean). A comparison result acquires no native status through that import.

## Catalogue coverage and duplicate control

The following baseline routing covers each of P01–P138 exactly once by principal topic. The last column counts profiles with `release_status = released` in the baseline database. A profile containing several applications does not make its primary paper the owner of all their ingredients.

| Home | P numbers | Profiles | Released at baseline |
|---|---|---:|---:|
| F0-A1 | 47, 121 | 2 | 2 |
| A | 07, 56, 76–79, 100–101, 109–111, 117, 120 | 13 | 13 |
| B | 09, 32, 41–46, 71, 81–82, 102, 119, 135 | 14 | 13 |
| C | 11, 13–16, 24–25, 34–40, 64–69, 83–85, 97–98, 113, 116, 123, 126, 134, 137 | 31 | 16 |
| D1 | 04–05, 08, 12, 26–30, 33, 80, 92, 94–96, 99, 104–105, 108, 122, 127–128, 130, 136, 138 | 25 | 13 |
| D2 | 06, 19–23, 31, 70, 72–75, 93, 103, 107, 124–125, 129 | 18 | 4 |
| E | 01–03, 10, 17–18, 49–55, 57–63, 87, 89–91, 106, 112, 114–115, 118, 131–133 | 32 | 21 |
| F | 48, 86, 88 | 3 | 2 |
| Total | P01–P138 | 138 | 84 |

The other 54 were `awaiting_paper_reassessment`. The [shared-anchor table](PAPER_SHARED_ANCHORS.tsv) lists all 74 canonical IDs used by multiple profiles, including 28 across different principal papers. It gives each one proposed place of exposition and one source profile. In 30 rows the reference profile still awaited paper reassessment. Those rows reserve a place in the plan only. The 1,418 links point to 1,334 distinct anchors. Equality of IDs detects exact reuse. Renamed or mathematically equivalent results still need a statement comparison.

* The labelled hull appears in P07, P26, P27 and P92. Keep the exact theorem in A. Develop reconstruction, error bounds and spectral ambiguity together in D1.
* The concrete `ff_logic_record_lpo` appears in P10, P48, P62 and P79. B owns the generic logical principle. E identifies the actual read and proves its calibration. A can omit that downstream illustration. F only needs the result.
* P02, P10 and P63 use the same marginal/joint counterexample. Give the witness in E once. F cites it at the step where a marginal argument would otherwise be substituted for a joint one.

### Source census for Z

At the baseline, the 3,339 registered module paths (2,620 native, 719 comparison) matched their stored source hashes. Counts below join `module_queue` to `anchors` by module and to the distinct anchor IDs of P01–P138 in `record_anchor_links`. A linked module has at least one such ID. Of the 1,334 linked anchors, 836 in 268 modules occur in at least one released profile. The census is a static coverage check. It includes inventory entries and generated support files. It supplies no new Lean build or claim of complete semantic review.

| Source directory | Modules | Modules with anchors | Modules with P links | Anchors | Anchors with P links |
|---|---:|---:|---:|---:|---:|
| CONTINUUM_RESEARCH | 719 | 229 | 14 | 2,208 | 33 |
| Foundation | 57 | 56 | 23 | 1,925 | 70 |
| GlobalOmega | 251 | 46 | 18 | 202 | 38 |
| Interdisciplinary | 32 | 17 | 11 | 32 | 22 |
| Interfaces | 733 | 211 | 105 | 473 | 270 |
| LocalStars | 330 | 103 | 45 | 297 | 137 |
| PHASE_II | 84 | 34 | 12 | 78 | 22 |
| PHASE_III | 977 | 469 | 196 | 3,032 | 736 |
| Pending | 1 | 0 | 0 | 0 | 0 |
| Research | 17 | 4 | 3 | 11 | 6 |
| Verification | 138 | 0 | 0 | 0 | 0 |
| Total | 3,339 | 1,169 | 427 | 8,258 | 1,334 |

For the exact registered-module pattern `Phase3_021?.*`, 108 modules have 1,619 anchors. The 93 without a P link account for 1,317 anchors. Only 52 anchors in the other 15 modules had such a link. The CL-99–114 integration receipts identify 41 modules and 706 distinct anchors with no P links at that baseline. The 16 proposed profiles select 66 of those 706. The remaining 640 include definitions, auxiliary lemmas and separate results. Neither a missing profile link nor an earlier manuscript-section link establishes a missing proof.

For Z, record each cited statement with its profile revision, exact declaration and source hash, layer, assumptions, review events, build evidence and public version. A narrow submitted profile enters a completed-result paper only after the [paper gate](../../PAPER_PLAN.md) passes for that revision. For new claims first search the existing proofs by statement and premises. Link an exact result, supply a missing specialization, or register the unmet assertion with its hypotheses and a checkable conclusion. Keep external physical interpretations outside that proof inventory unless a precise mathematical model has been specified.
