# Paper E · From mode weights to detector records

**Discussion draft for independent review.** Editor Jan Seeck. Formalization by OpenAI (Sol 6.x, Astra 6.3, Dot). Review team Anthropic (Claude Opus 5.5, Fable 5.2). Claude contributed the tracking proof and proposed repeated contact, pulse spacing, multi-output and late-choice tests. Claude's Review 8 concerns [946e9cbb](https://github.com/antaris82/CNNA-Research/commit/946e9cbb02344c7c470410e8496bf21cf807b9c5). The extensions since then are unsealed.

[Manuscript PDF](CNNA_Two_Channel_Measurement_Prototype.pdf) · [LaTeX source](CNNA_Two_Channel_Measurement_Prototype.tex) · [Proof and assumption map](trigger/README.md) · [Execution](execproof/README.md) · [Audit](evidence/README.md) · [Remaining obligations](OBLIGATIONS.md)

## K9 and executable input

This unsealed revision of [Review 16](https://github.com/antaris82/CNNA-Research/commit/ddfb9de1801d4f095ef21cb7529acf0bd4a009a7) distinguishes the two preloads in the [manuscript appendix](CNNA_Two_Channel_Measurement_Prototype.pdf#page=71). It prioritizes the lag-one test and separates a model-based sample-size estimate from observations. Run [check_appendix.py](check_appendix.py) with Python 3 for the numerical controls.

The [decimal input study](../parser_reference/README.md) adds three native modules to the 498 in Review 16. Both executables now use the same verified parser. Their comparison with Lean's standard parser is outside the prototype. The historical review reports, seals and logs below still describe their original revisions.

## Review 16 · Can the signal write its own control?

[New pages, 56–61](CNNA_Two_Channel_Measurement_Prototype.pdf#page=56) · [Proof map](unit16/README.md) · [Online experiment](unit16/Unit16Installation.lean) · [Unitary detector](unit16/Unit16Device.lean) · [Sharp bound](unit16/Unit16Removed.lean) · [Calculations](unit16/check_backaction.py) · [Checks](evidence/review16/README.md) · [Claude and Dot](REVIEW16.md)

One H17 source drives a modified coherent receiver. The depleted field goes into the next step. A fixed detector produces correlated markers from the stored component. The sum of marker readings scales with their number. The weight of the marked branch stays fixed. On the active sector, tripling the interaction time gives the cubic lamp law. On split inputs that identity fails for the entire signal. An isolated cell faces a sharp bound on its response to the Ready input.

The controlled coupling, marker supply, storage ages and internal duration are apparatus choices. The balance of local readings has no independent work source. The earlier coincidence tests refer to other readout laws. This revision awaits independent review.

## Review 15 · Can the switches be unitary?

[New pages, 50–55](CNNA_Two_Channel_Measurement_Prototype.pdf#page=50) · [Proof and assumption map](unit15/README.md) · [Fuel and aperture](unit15/Unit15Fuel.lean) · [Calibration](unit15/Unit15Sharp.lean) · [Controls](unit15/check_units.py) · [Checks](evidence/review15/README.md) · [Claude and Dot](REVIEW15.md)

A reversible four-port operator replaces the H17 splitter with equality of every state in the initialized run. Two distinct obstructions remain for a common additive reservoir. The source fails a two-phase separation test. A positive quadratic receiver readout has a sharp worst error of at least $1/5$ on three calibration probes once the bright input saturates.

H18 supplies a fixed complex unitary on an enlarged register. Two prepared controls reproduce the cubic lamp response at unit gain. The proof gives an optimality bound, an actual reserve debit on the original port and a nonzero response without a signal when the reserve is charged. The control preparation and the timed coupling to the captured bank remain open. No new claim of physical click formation or experimental agreement is made. Both independent reviews are pending.

## Review 14 · One finite evolution

[New pages, 45–49](CNNA_Two_Channel_Measurement_Prototype.pdf#page=45) · [Proof guide](live14/README.md) · [Step and account](live14/Live14Omega.lean) · [No divider](live14/Live14Direct.lean) · [Trace](evidence/review14/trace.csv) · [Author checks](evidence/review14/README.md) · [Review request](REVIEW14.md) · [All files](FILES.md)

H17 replaces the second preparation with a live withdrawal from the existing source. Initially both fields and delay lines are empty. The same transition advances the source, both lines, the outgoing field and the bench with its two H12 receivers. Contact gaps follow from the pilot. At sufficient receiver gain the source needs no additional divider. We prove the norm identity, the sharp local source condition and the full comparison with the earlier receiver calculation.

The pilot, matched supply, switches, gains, routes and residual channel are model choices. The two regimes trade service time against gain for finite stocks. One fixed positive pilot gain cannot sustain exact local balance for all lengths in this design. Material coupling, renewal and physical clicks remain open. The 58-page draft awaits independent checks by Claude and Dot before main. Earlier entries refer to their respective revisions.

## Review 13 · Linked clocks and optical ranging

[New pages, 40–44](CNNA_Two_Channel_Measurement_Prototype.pdf#page=40) · [Proof guide](link13/README.md) · [Existing structures](link13/Inventory.md) · [Full trace](evidence/review13/trace.csv) · [Author checks](evidence/review13/README.md) · [Independent reviews requested](REVIEW13.md) · [All study files](FILES.md) · [Catalogue](links/README.md)

From a stored receiver cell, its age and an optical echo, [trace_to_source](link13/Link13Record.lean) recovers the originating input row and connects it to the edge of a divided source oscillator. [joint_experiment](link13/Link13Experiment.lean) uses one timing protocol for both arms. The existing complex structure on the port intertwines the oscillator and transverse rotation. Its oriented triangular area is a dimensionless scale. A common dilation survives fixing light speed and action. One measured nonzero echo would calibrate the common tick under the stated assumptions.

The pilot, divider, echo calibration and second preparation are specified apparatus choices. A joint live transfer, a laboratory herald and an absolute energy and time assignment remain open. The 53-page draft is for independent review by Claude and Dot before main. Earlier entries below refer to their respective revisions.

## Review 12 · Rotation and source records

[New proofs](source12/README.md) · [Optical sources](source12/Sources.md) · [Verification](evidence/review12/README.md) · [Claude and Dot](REVIEW12.md) · [Complete study index](FILES.md) · [Catalogue and dependencies](links/README.md)

Sections 9.8–9.12 of the 48-page manuscript generate the rotating sequence from equal pairs and give a separate source control with no preloaded list of trigger times. For every requested finite receiver train, an adequately charged and amplified source produces the signed inputs. Its fresh full marks are four or five raw source steps apart. Any fixed finite pilot gain eventually misses a full mark. Reading the terminal records and preparing the receiver input are two operations. The two clocks are not identified.

Identifying every source mark with an observed herald at one nanosecond per step fails the aggregate rate comparison. This model does not yet prepare a physical photon pair or produce a third photodetection. Run **python3 -B check_review12.py** for the [source](source12/check_source.py), [trigger](source12/check_pilot.py), [timing](source12/check_clocks.py) and earlier checks. The new Lean entry point is [Pilot12Experiment](source12/Pilot12Experiment.lean). **Keep this revision off main pending independent reviews by Claude and Dot.** Earlier sections and logs describe their own revisions.

## Review 11 · Ordered returns and elapsed time

[Public repository](https://github.com/antaris82/CNNA-Research) · [All study files](FILES.md) · [External sources and catalogue](links/README.md) · [Review by Claude and Dot requested](REVIEW11.md)

Sections 9.5–9.7 of the 43-page draft give the two normalized B-to-A limits for the rotating H6 input. They are about 0.029406 at lag 100 and 0.001592 at 752. The [proof map](lag11/README.md) covers the observed denominator, [certified values](cert11/README.md), fixed-index errors and common finite detector runs. The [receiver clock](clock11/README.md) identifies elapsed rounds with the Lorentz projection in the marked frame under the specified embedding. One common additive time conversion has one scale. Taking 1 ns per round is a proposed calibration.

The [sensitivity study](noise11/README.md) separates herald loss, output loss, background, preparation drift and timing. For complete trial sequences use [the consecutive analyzer](heralds/README.md). With gaps and original update indices use [the indexed analyzer](noise11/indexed.py). Both examples are synthetic. Run **python3 -B check_review11.py** for the finite checks. The [audit](evidence/review11/README.md) covers 28 added Lean modules. **Claude and Dot must both review this commit before main.** The entries below concern earlier versions.

## Review 10 · What can be tested at a beam splitter?

[Public repository](https://github.com/antaris82/CNNA-Research) · [All study files](FILES.md) · [Research catalogue and source files](links/README.md) · [Ordered-herald analysis](heralds/README.md) · [Example CSV](heralds/synthetic.csv) · [Review by Claude and Dot](REVIEW10.md)

Sections 9.2–9.4 specify tests using the order of the heralds. For constant half-doses under H6, one genuine same-arm pair on consecutive heralds would refute the proposed assignment. For rotating doses the normalized B-to-A ratio at lag two tends to 1.8324, compared with 95/64 for independent trials with the same weights. The two preparations must be distinguished experimentally. H9 recovers the interval signs after calibration. It does not calibrate click rates. The new CSV contains simulated labels only.

Run **python3 -B check_review10.py** for the manifest, numerical controls and analysis tests. Review 9's Lean sources and logs are unchanged. The exploratory returns are separate calculations. **Both Claude and Dot must review this revision before main.** Neither report is recorded here.

## Review 9 · When is a pause necessary?

[Proof map and review request](REVIEW9.md) · [Common run](fast9/FastRun.lean) · [Local equivalence](fast9/FastOptimal.lean) · [Numerical reconstruction](numerics/pause_recheck.py) · [Arrival times](numerics/arrival_check.py) · [6,000 blocks as CSV](evidence/completions_9.csv)

The 40-page draft starts from Dot's [766c4094](https://github.com/antaris82/CNNA-Research/commit/766c40944f8e5801d1476d4cf171ec81ade811f4). In §8.19 the H12 receiver already completes 816 records on admission, so 33,568 source ticks suffice in the 6,000-block example. Every contact interval ends settled. The duration, finite error test and timing controls are separate from the Lean proof. §§9–11 compare the observed triples and the published noise estimate, distinguish H10 readiness from a physical metastable detector, and separate MI2 from the joint herald experiment.

Run **python3 -B check_review9.py** for the manifest and finite controls. For a fresh Lean replay use the checkout instructions below. The package contains 238 study modules. The threshold-rigidity branch receives a separate check.

## Review 8.1 · Variable spacing

[Supplementary review](REVIEW8_VARIABLE.md). Two new proof modules extend the sufficient-gap argument to certified rowwise release schedules with one shared receiver run. The separate 6,000-block interval replay uses 34,384 source ticks rather than 108,000, saving 68.2%; the fixed detector equation is unchanged. The earlier 232 study modules remained byte-identical. That 38-page revision contained 234 modules.

## Review 8

[Start with the claim and test map](REVIEW8.md). The parent 37-page draft uses mode amplitudes, output weights, detector states and time intervals. Technical implementation details are in [proof notes](PROOF_NOTES.md). All 201 parent proof modules are unchanged. The parent Review 8 study contains 232 modules, including ten additional frozen dependencies.

* **One run.** [PadRun.one_run](pad8/PadRun.lean) connects a finite, pre-spaced input to the ballistic transport, both active H12 detectors and a common supply. [Proof map](pad8/PROOF.md). See §§8.17–8.20 for service cost, the two distinct clocks, a finite error tolerance and the [analytical estimates](numerics/Spacing.md).
* **Testable limits.** [Passive and controlled operations](dot8/PROOF.md) and [several outputs](many8/PROOF.md) address the questions in [Stör's post 18](https://www.astronews.com/community/threads/a-qft-based-quantum-universe-without-many-worlds.12619/post-157189). §§10.4–10.5 separate optical predictions, prescribed counting rules and groups of physical events.
* **Run the checks.** From this directory use python3 -B check_review8.py for all new numerical comparisons. This verifies the manifest and import pins. The separate Lean instructions below build and replay the proof modules.

## Review 7 history

[Start with the proof and test map](REVIEW7.md). The 31-page draft updates §8.16 and §§10.1–10.3. All 157 parent proof modules are unchanged. The new 44 modules bring the study to 201. This is a separate, unsealed review branch.

* [Four captured blocks](breach/PROOF.md) refute automatic control of the unfilled weight for the H12 receiver in both geometries. [Local service](service/PROOF.md) restores the contact-indexed reference using the same tape update with additional holds. The added clock and buffer remain physical assumptions.
* [H11 with old records](ancillary/PROOF.md) gives zero new full releases at positive weak input. A [short control](numerics/ray_check.py) and a rotation argument test positive homogeneity at fixed gain without overload. These conclusions concern the selected event criterion.
* [H6 preload ensembles](ensemble/PROOF.md) with identical marginals yield joint limits zero or one eighth. No distribution of initial states is derived.

## Review 6 history

[Start here for the independent checks](REVIEW6.md). Sections 8.10–8.15 and 10.1 give the new results. The short answer to the physical question remains open. Single-cell saturation, projected mass, a macroscopic response and a heralded click are four distinct observables.

* **H11**. For every fixed finite normalized gain $g≥1$, one common positive gap and a finite length work in both settings on the ideal train. Every window of that length after startup contains a block with **all eight fresh projections below one minus that gap**. [Lean theorem](sweep/RobustGap.lean) · [proof map](sweep/PROOF.md) · [algorithm and scope](algorithm/PROOF.md).
* **H12**. After $k$ received blocks, $κ>1$ and sufficient additional supply ensure at least $k-1$ full positions after a residue-dependent wait. [Native bounds](completion/PROOF.md). For $κ≥2$, stopped counts can exceed the reference on a positive lower density of lengths. [Paper argument](numerics/Settled.md). The ongoing completion process still needs its own analysis.
* **Response and back-action**. The [dim-source test](sweep/DimResponse.lean) separates mean positive storage from a fixed event cut. The [auxiliary constraint](completion/H12Auxiliary.lean) quantifies the failure of a fixed additive isometric extension for one actual pair. Sections 10–11 compare with Stör's [post 17](https://www.astronews.com/community/threads/a-qft-based-quantum-universe-without-many-worlds.12619/post-157188) and the [Entropy paper](https://doi.org/10.3390/e28111265).

## Fixed gains and delayed completions

Read Sections 8.9–8.15, pp. 17–23, with the [native scope](fixed/README.md) and the [analytic recurrence argument](numerics/Recurrence.md).

| Question | Result | Main check |
|---|---|---|
| Can an undisturbed passive receiver supply gain? | The corrected one-contact adapter has receipt weight bounded by input perturbation energy. Readiness remains unchanged without input. | [Dot controls](adapter/README.md) |
| What does tracking establish? | For $g=KP\ge1$ and dose increments at most $P$, projected output tracks input to one price per arm. The mean projected increment on the rotating train is $T/2$. | [Tracking](tracking/README.md), [prefix theorem](fixed/ArmRate.lean) |
| Can that coincide with no full events? | For the ideal train at $0\le g<337/256$ every used cell stays below one. A [tighter onset enclosure](numerics/Band.md) uses external integer computations. | [Weak gain](fixed/WeakGain.lean), [gap](fixed/GainBridge.lean) |
| Could a different exclusive word survive H11? | At each fixed finite gain some blocks must be empty, with a uniform gap bound for the ideal corrected sequence. General recurrence is native. The explicit shorter bounds have a separate analytic proof. | [Barrier](fixed/CaptureBarrier.lean), [offset test](fixed/OffsetWitness.lean), [certificates](numerics/net_bound.py) |
| What changes under H12? | A positive seed completes in finite time for old-cell gain $\kappa>1$, subject to reserve. Completion time is unbounded across seeds. Two arms can finish together. | [Machine and counterexample](regrowth/PROOF.md) |
| What happens on the specified rotor? | At $K=1995$ and $P=3033/1024$ the 5,999 tested post-start blocks have 724 non-single blocks under H11 and six under H12 with $\kappa=2$. | [Independent finite checks](numerics/README.md) |

A full event in this table means the first unit output projection of a model element. H12 can complete a superposition of ages. There is no experimental identification, measured dark rate, dead time or herald input. H11's lower-density argument uses the protected roll and does not apply to H12.

## Read the two experiments separately

**Single release, p. 16.** Two identical precharged Ω elements receive scores from a free CL-288 collision stream. At tick three one changes into an age-one record and the other stays charged. The same record persists at every later tick. Only the onsets change in a control giving **two releases at tick two**. See [WindowWitness](window/WindowWitness.lean), [ThresholdControl](trigger/ThresholdControl.lean) and [the detector law](window/README.md).

**Finite rotating train, pp. 14–15.** One ballistic transport supports two-sided ranging and reception. A fixed nonlinear update acts on the transport carrier and a finite supply of two-arm detector elements. It reads stored input and output amplitudes. Both delay settings produce the full reference sequence on any specified finite horizon with adequate gain and supply. No fixed nonnegative gain gives the exact state sequence for all horizons. Compare [finite_prototype](trigger/BenchProtocol.lean) with [neither_setting](readthrough/NoExactTrace.lean). This is a new way to realize finite H6 marks under H10–H11. The infinite lag limits remain properties of the reference word.

**Physical scope.** The supplied nonlinear gate, onset, access to the entire local store and finite charged supply are detector hypotheses. Norm conservation does not imply a joint linear unitary. A material avalanche, herald, macroscopic stability and recovery are open. Identification of an input block with a trial at Guerreiro's apparatus is an experimental hypothesis.

### Try it

Run `python3 window/check_window.py` and `python3 readthrough/check_active.py` here for two independent, exact Python calculations with no external packages. The [Lean program](execproof/io/Demo.lean) evaluates the native binary algorithm behind Figure 1. [Gain.lean](execproof/io/Gain.lean) checks a sufficient finite margin condition. The [observed trace](evidence/contacts.csv) and [gain checks](evidence/executed.log) are reproduced by the replay below.

The 21-row test uses normalized gain $g=KP$. At $g=202$ the condition fails and at $203$ it holds. The longer [calculation](evidence/check_active.log) instead uses integer $K$ with $P=3033/1024$. In blocks 0–2072, $K=1995$ succeeds while $1994$ gives a partial release in block 345. The two programs parameterize gain differently. No step evaluates an arbitrary infinite Hilbert vector.

## Earlier arrival and station results

Starting from [c2b812c5](https://github.com/antaris82/CNNA-Research/commit/c2b812c505f7f1423e61d33a2b90ebf94d42416a), the previous revision added 25 native modules to its original 33. Those results are in §8, pp. 10–13. [Start with the argument and its hypotheses](space/README.md).

| Question | Lean entry point | Result |
|---|---|---|
| Can one finite source reproduce the rotating packets? | [TrainBridge](train/TrainBridge.lean), [TrainLag](train/TrainLag.lean) | Yes, the complete sequence is precomputed. Fixed-address readings preserve both contacts and the corrected lag law. [Construction and clock](train/README.md). |
| Is first arrival guaranteed by a finite cone? | [FrontDistance](front/FrontDistance.lean), [FrontAttenuation](front/FrontAttenuation.lean) | A two-sided ranging law for specific coins, a trapping counterexample and a decaying front below any fixed sensitivity. [Proof](front/FRONT.md). |
| Can a stationary probe be located? | [Ranging](space/Ranging.lean), [UniformSign](space/UniformSign.lean) | Two launch tests determine the signed cell. The interval signs are forced for every admitted axial projection with distinct stations exactly when $2m<d$ at equal slots. |
| Can the same dynamics give all three signs? | [Ambiguity](space/Ambiguity.lean) | Yes, when $m=d$ and the laboratory baseline is unspecified. The charts hold the projected splitter fixed. |
| Are the two settings tied to actual amplitudes? | [WriterRoute](space/WriterRoute.lean), [OpticalMeter](space/OpticalMeter.lean) | Pointwise equality of the prepared ballistic and protected readouts. Both sets of delays, strict conditional signs and corrected pair statistics. The earlier ranging test uses a different coin. Section 8.6 gives the common ballistic construction. |
| Does the serial counter require joint arbitration? | [SerialLocal](serial/SerialLocal.lean), [review](serial/Review.md) | Asymmetric local comparisons suffice on the rational fixed-total domain after the balanced first pair. A variable-total example defeats that inference. H6 remains a hypothesis. |

**Dependency status.** Six modules of the [CL-291 candidate](../../../../candidates/CL-291/b4f76474a9d145599a0b317fc1226fda/) are included by source hash. They are outside the production path in this checkout. See also the [original prototype](../register_complexity/temporal/limits/prototype/) and [local studies](../register_complexity/temporal/limits/prototype/local/). This review package makes no change to these dependencies.

## Previous lag theorem

For the rotating preparation $q_*=(1,-1)$, the initial empty balances and the calibrated maximal readout, set $p=\arccos(3/4)/\pi$ and $b=\arccos((2\sqrt7-3)/4)/\pi$. With B at block $k$ first and A at $k+\ell$,
$$
C_\ell=\lim_{M\to\infty}\frac1M\sum_{k=1}^M D_B(k)D_A(k+\ell),\qquad
C_0=0,\quad C_1=(1-p-b)/2,\quad C_2=(7p+b-1)/2.
$$

[Theorem 8](formal/LagLimits.lean) is closed. No parameter asks for the limiting frequencies, density of the orbit, a trigonometric oracle or a discrepancy estimate. The exact [separation](angle/CosSeparation.lean) $C_1<1/4<C_2$ uses polynomial bounds. The observable and its differentiation from the comparison experiment are on pp. 7–9, 13 and 17–18.

| Proof layer | Inspect | What is established |
|---|---|---|
| Detector predicate | [LagExperiment](coding/LagExperiment.lean) | The native pulse at $i$ is the mark in block $i+1$. The ordered product equals one exactly for the two actual signals, using the existing trace. Finite readings admit a common refinement over all specified lags. |
| Finite identities | [LagPulses](coding/LagPulses.lean), [LagMasks](coding/LagMasks.lean), [LagCoding](coding/LagCoding.lean) | Resolve integer boundaries and the two masks before taking any limit. The second lag pairs a shifted even subsequence with the odd one. |
| Exact constants | [CosAngle](angle/CosAngle.lean), [CosUnique](angle/CosUnique.lean), [Angle notes](angle/Angle.md) | Build a rational Cauchy name by the two half-angle branches. Its modulus and uniqueness on the native domain are proved. |
| Turn addition | [LagCarry](carry/LagCarry.lean), [LagAdd](carry/LagAdd.lean), [LagOrient](formal/LagOrient.lean), [LagPhase](formal/LagPhase.lean) | Derive a carry from the three actual sine signs. Doubling a bounded addition defect forces zero. Nonreturn of the native binary port makes every positive displacement strictly internal to the turn interval. |
| Arc counts | [LagDensity](formal/LagDensity.lean), [LagArc](formal/LagArc.lean), [LagLengths](formal/LagLengths.lean) | Subtractive descent yields dense displacements. The telescoping error is bounded by the shift. The lower cut is a difference of two upper intervals. |
| Ordered means | [LagCesaro](formal/LagCesaro.lean), [LagLimits](formal/LagLimits.lean) | All horizons, including odd lengths, use the same denominator. Theorems `theorem_eight` and `finite_realization` prove convergence and the order of quantifiers for finite preparations. |
| Time and readout | [ScreenMeter](lorentz/ScreenMeter.lean), [LagFrame](formal/LagFrame.lean) | The transported projection equals the paid register weight. Frame and storage-age choices preserve each joint mark if analyzers are transported too. This says nothing about transforming gate widths in seconds. |
| Static control | [StaticControl](static/StaticControl.lean), [StaticPreload](static/StaticPreload.lean) | Repeated equal packets and empty balances give alternating double and empty blocks. Presupplying opposite half-intervals for the initial balances gives exclusivity. |

## Formal boundary

Lean 4.35.0, native `TreeN`, `QStar`, `Quad` and `TreeR QStar`. The proof path imports no Mathlib module or scalar bridge. Ordinary real notation is justified by the uniqueness of the normalized angle and the elementary double-angle identities in the paper. A theorem transporting these results to Mathlib's `Real.arccos` or `Filter.Tendsto` would also have to identify the scalar completions, order, natural casts, principal branch and convergence notions. It is not part of this dependency graph. The Python calculations and Lean environment inspection are outside the mathematical development.

The ideal theorem uses the actual response orbit, register and counter identities of the study. The earlier lag result assumes H6. The active extension replaces that rule on finite runs under the new response law. Preloading, calibration and the marker preparation remain choices. There is no autonomous heralded laser or interpretation as a complete measurement theory.

## Reproduce from a checkout

Run in the repository root, with the pinned Lean toolchain and Python 3.10 or later. Use a fresh checkout for a cache-independent review. The study reads the previous source files at their tracked paths and creates an isolated temporary directory for the bare Lean modules.

~~~sh
set -eu
S=knowledge/reports/PAPER_E/measurement_prototype
(cd "$S" && sha256sum -c SHA256SUMS)
lake build $(cat "$S/evidence/roots.txt")
lake env python3 "$S/replay.py" --logs "$(mktemp -d)"
python3 -B "$S/numerics/hold_check.py"
python3 -B "$S/check_review16.py"
python3 -B "$S/numerics/ray_check.py"
python3 -B "$S/ancillary/preloaded_check.py"
python3 -B "$S/ensemble/grid_check.py"
python3 "$S/window/check_window.py"
python3 "$S/readthrough/check_active.py"
python3 "$S/check_lags.py"
python3 "$S/lorentz/check_lorentz.py" --max-lag 64
python3 "$S/static/check_static.py"
python3 "$S/train/check_train.py"
python3 "$S/front/check_front.py"
python3 "$S/serial/audit_lags.py"
python3 "$S/space/check_routes.py"
python3 "$S/numerics/check.py"
~~~

The three evidence inventories give module names, SHA-256 and repository paths for external build inputs. [Mirror provenance](dot8support/PROVENANCE.md) covers the additional vendored sources. They bind 1,179 product files and 142 additional files (136 upstream studies and six CL-291 sources). The existing study copy of `JointStep` is byte-identical to `Phase3_0261.CL288JointStep`. After checking equality the script uses a single-line temporary adapter, `import Phase3_0261.CL288JointStep`. No tracked upstream file is rewritten. Any source mismatch stops the replay.

The [scope report](evidence/README.md) and [extension report](evidence/review16/README.md) distinguish the 498 proof modules from the 142 upstream entries, 18 additional calibration modules, Lean executables and finite integer checks. The 440 parent proof modules are unchanged.

[Two optical paths](evidence/check_routes.log) · [Wavefronts](evidence/check_front.log) · [Calibrated source](evidence/check_train.log) · [Independent lag arithmetic](evidence/audit_lags.log)

[Compiler](evidence/review9/build.log) · [Axioms](evidence/review9/axioms.log) · [Kernel](evidence/review9/kernel.log) · [Lag checks](evidence/check_lags.log) · [Lorentz checks](evidence/check_lorentz.log) · [Static checks](evidence/check_static.log)

To rebuild the stand-alone manuscript, run pdfLaTeX twice on the source. It needs no external figures or bibliography file. The PDF checksum identifies the supplied binary. A locally generated PDF can have a different timestamp or font subset.

## Review request

Start with [REVIEW16.md](REVIEW16.md), [REVIEW15.md](REVIEW15.md), [REVIEW14.md](REVIEW14.md) and [REVIEW13.md](REVIEW13.md). For earlier claims see [REVIEW12.md](REVIEW12.md), [REVIEW11.md](REVIEW11.md), [REVIEW10.md](REVIEW10.md), [REVIEW9.md](REVIEW9.md) and the [audit guide](trigger/README.md). Independently test whether a comparator, a chosen release time, a global arbitration rule or an unaccounted supply enters the step. Check the different delays, the one-tick latency in the separate collision experiment and the scope of the no-fixed-gain theorem. Report the commit and SHA256SUMS. No catalogue action is requested by this document.
