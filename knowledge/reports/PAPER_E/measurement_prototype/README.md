# Paper E · From mode weights to detector records

**Discussion draft and native Lean study for independent review.** Editor Jan Seeck. Formalization by OpenAI (Sol 6.x, Astra 6.3, Dot). Review team Anthropic (Claude Opus 5.5, Fable 5.2). These are project credits. The new proofs, manuscript changes and verification scripts are by ChatGPT for this extension. Claude's manuscript report concerns [the previous draft](https://github.com/antaris82/CNNA-Research/tree/cab618d8e20b8169bb90fd1b4d56e944d91bd45c/knowledge/reports/PAPER_E/measurement_prototype). **Independent review of this revision is pending.** No approval, catalogue event, sealed candidate or integration is represented here.

[Manuscript PDF](CNNA_Two_Channel_Measurement_Prototype.pdf) · [LaTeX source](CNNA_Two_Channel_Measurement_Prototype.tex) · [Independent calculations](CHECKS.md) · [Open proof obligations and controls](OBLIGATIONS.md) · [3+1 geometry](lorentz/Lorentz.md)

## Review of the arrival and station extension

Direct parent [c2b812c5](https://github.com/antaris82/CNNA-Research/commit/c2b812c505f7f1423e61d33a2b90ebf94d42416a). All 33 previous Lean modules are unchanged. This branch adds 25 native modules. The new results are in §8, pp. 10–13. [Start with the argument and its hypotheses](space/README.md).

| Question | Lean entry point | Result |
|---|---|---|
| Can one finite source reproduce the rotating packets? | [TrainBridge](train/TrainBridge.lean), [TrainLag](train/TrainLag.lean) | Yes, the complete sequence is precomputed. Fixed-address readings preserve both contacts and the corrected lag law. [Construction and clock](train/README.md). |
| Is first arrival guaranteed by a finite cone? | [FrontDistance](front/FrontDistance.lean), [FrontAttenuation](front/FrontAttenuation.lean) | A two-sided ranging law for specific coins, a trapping counterexample and a decaying front below any fixed sensitivity. [Proof](front/FRONT.md). |
| Can a stationary probe be located? | [Ranging](space/Ranging.lean), [UniformSign](space/UniformSign.lean) | Two launch tests determine the signed cell. The interval signs are forced for every admitted axial projection with distinct stations exactly when $2m<d$ at equal slots. |
| Can the same dynamics give all three signs? | [Ambiguity](space/Ambiguity.lean) | Yes, when $m=d$ and the laboratory baseline is unspecified. The charts hold the projected splitter fixed. |
| Are the two settings tied to actual amplitudes? | [WriterRoute](space/WriterRoute.lean), [OpticalMeter](space/OpticalMeter.lean) | Pointwise equality of the prepared ballistic and protected readouts. Both sets of delays, strict conditional signs and corrected pair statistics. The train and the ranging test use different transport parameters. |
| Does the serial counter require joint arbitration? | [SerialLocal](serial/SerialLocal.lean), [review](serial/Review.md) | Asymmetric local comparisons suffice on the rational fixed-total domain after the balanced first pair. A variable-total example defeats that inference. H6 remains a hypothesis. |

**Dependency status.** Five modules of the [CL-291 candidate](../../../../candidates/CL-291/b4f76474a9d145599a0b317fc1226fda/) are included by source hash. They are outside the production path in this checkout. See also the [original prototype](../register_complexity/temporal/limits/prototype/) and [local studies](../register_complexity/temporal/limits/prototype/local/). This review package makes no change to these dependencies.

## Previous lag theorem

For the rotating preparation $q_*=(1,-1)$, the initial empty balances and the calibrated maximal readout, set $p=\arccos(3/4)/\pi$ and $b=\arccos((2\sqrt7-3)/4)/\pi$. With B at block $k$ first and A at $k+\ell$,
$$
C_\ell=\lim_{M\to\infty}\frac1M\sum_{k=1}^M D_B(k)D_A(k+\ell),\qquad
C_0=0,\quad C_1=(1-p-b)/2,\quad C_2=(7p+b-1)/2.
$$

[Theorem 8](formal/LagLimits.lean) is closed. No parameter asks for the limiting frequencies, density of the orbit, a trigonometric oracle or a discrepancy estimate. The exact [separation](angle/CosSeparation.lean) $C_1<1/4<C_2$ uses polynomial bounds. The observable and its differentiation from the comparison experiment are on pp. 7–9 and 13–15.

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

The ideal theorem uses the actual response orbit, register and counter identities of the study. Packet injection from each turn, maximal payment at contacts, calibration and the marker preparation are retained protocol choices. There is no autonomous heralded laser or interpretation as a complete measurement theory.

## Reproduce from a checkout

Run in the repository root, with the pinned Lean toolchain and Python 3.10 or later. Use a fresh checkout for a cache-independent review. The study reads the previous source files at their tracked paths and creates an isolated temporary directory for the bare Lean modules.

~~~sh
set -eu
S=knowledge/reports/PAPER_E/measurement_prototype
(cd "$S" && sha256sum -c SHA256SUMS)
lake build $(cat "$S/evidence/roots.txt")
lake env python3 "$S/replay.py" --logs "$(mktemp -d)"
python3 "$S/check_lags.py"
python3 "$S/lorentz/check_lorentz.py" --max-lag 64
python3 "$S/static/check_static.py"
python3 "$S/train/check_train.py"
python3 "$S/front/check_front.py"
python3 "$S/serial/audit_lags.py"
python3 "$S/space/check_routes.py"
~~~

The two TSV inventories give the module name, SHA-256 and repository path of every discovered upstream source. They bind 1,169 product files and 138 additional files (133 upstream studies and five CL-291 sources). The existing study copy of `JointStep` is byte-identical to `Phase3_0261.CL288JointStep`. After checking equality the script uses a single-line temporary adapter, `import Phase3_0261.CL288JointStep`. No tracked upstream file is rewritten. Any source mismatch stops the replay.

The author checked the 1,307 upstream blobs against the Git tree of the parent. A product cache was used with additional targeted builds. The [upstream study rebuild](evidence/upstream-order.log) compiled all 138 dependencies and the first 56 modules in isolation. After adding Ranging and UniformSign, the final replay rebuilt all 58 package modules with the upstream objects on the search path. It used warnings as errors, an axiom check of every package declaration and Lean kernel replay. The listed probes and totals are in [axioms.log](evidence/axioms.log). Generated equation lemmas can change owners with import order, as [reproduced on the previous revision](serial/Review.md). A [separate kernel replay](evidence/selected-kernel.log) targeted 12 upstream modules. The default commands above rebuild all studies. A cold build of the entire production repository and external review of this revision remain outstanding.

[Two optical paths](evidence/check_routes.log) · [Wavefronts](evidence/check_front.log) · [Calibrated source](evidence/check_train.log) · [Independent lag arithmetic](evidence/audit_lags.log)

[Compiler](evidence/build.log) · [Axioms](evidence/axioms.log) · [Kernel](evidence/kernel.log) · [Lag checks](evidence/check_lags.log) · [Lorentz checks](evidence/check_lorentz.log) · [Static checks](evidence/check_static.log)

To rebuild the stand-alone manuscript, run pdfLaTeX twice on the source. It needs no external figures or bibliography file. The PDF checksum identifies the supplied binary. A locally generated PDF can have a different timestamp or font subset.

## Review request

Check the quantifiers in `calibrated_test` and `reference_run` first. In particular, try reversing the sign of B, removing a silent write, reading the incoming component, changing the baseline at fixed travel times, taking a fixed detection threshold and pairing equal raw ticks. Verify the theorem hypotheses in the previous lag study as well. Attach any assessment to the exact commit and SHA256SUMS. No catalogue action is requested by this document.
