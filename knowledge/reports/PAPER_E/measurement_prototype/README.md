# Paper E · From mode weights to detector records

**Discussion draft and native Lean study for independent review.** Editor Jan Seeck. Formalization by OpenAI (Sol 6.x, Astra 6.3, Dot). Review team Anthropic (Claude Opus 5.5, Fable 5.2). These are project credits. The new proofs, manuscript changes and verification scripts are by ChatGPT for this extension. Claude's manuscript report concerns [the previous draft](https://github.com/antaris82/CNNA-Research/tree/cab618d8e20b8169bb90fd1b4d56e944d91bd45c/knowledge/reports/PAPER_E/measurement_prototype). **Independent review of this revision is pending.** No approval, catalogue event, sealed candidate or integration is represented here.

[Manuscript PDF](CNNA_Two_Channel_Measurement_Prototype.pdf) · [LaTeX source](CNNA_Two_Channel_Measurement_Prototype.tex) · [Independent calculations](CHECKS.md) · [Open proof obligations and controls](OBLIGATIONS.md) · [3+1 geometry](lorentz/Lorentz.md)

Base commit [4d5a0f8e](https://github.com/antaris82/CNNA-Research/commit/4d5a0f8e954d3917573e83e09e68a5793f1fe8ba). The earlier [prototype](../register_complexity/temporal/limits/prototype/) and [local readout studies](../register_complexity/temporal/limits/prototype/local/) are in the same checkout.

## What to check first

For the rotating preparation $q_*=(1,-1)$, the initial empty balances and the calibrated maximal readout, set $p=\arccos(3/4)/\pi$ and $b=\arccos((2\sqrt7-3)/4)/\pi$. With B at block $k$ first and A at $k+\ell$,
$$
C_\ell=\lim_{M\to\infty}\frac1M\sum_{k=1}^M D_B(k)D_A(k+\ell),\qquad
C_0=0,\quad C_1=(1-p-b)/2,\quad C_2=(7p+b-1)/2.
$$

[Theorem 8](formal/LagLimits.lean) is closed. No parameter asks for the limiting frequencies, density of the orbit, a trigonometric oracle or a discrepancy estimate. The exact [separation](angle/CosSeparation.lean) $C_1<1/4<C_2$ uses polynomial bounds. The observable and its differentiation from the comparison experiment are on pp. 7–11.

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
~~~

The two TSV inventories give the module name, SHA-256 and repository path of every discovered upstream source. They bind 1,163 product files and 130 study files. The existing study copy of `JointStep` is byte-identical to `Phase3_0261.CL288JointStep`. After checking equality the script uses a single-line temporary adapter, `import Phase3_0261.CL288JointStep`. No tracked upstream file is rewritten. Any source mismatch stops the replay.

The author used a source-checked local product cache and compiled the outstanding dependencies, then ran `replay.py --reuse-studies` on that dependency set. This rebuilds every new module in isolation with warnings as errors, checks the axioms of every new declaration, and runs a targeted kernel replay. The default command above rebuilds the upstream studies as well. A full cold repository build has not been run by the author.

[Compiler](evidence/build.log) · [Axioms](evidence/axioms.log) · [Kernel](evidence/kernel.log) · [Lag checks](evidence/check_lags.log) · [Lorentz checks](evidence/check_lorentz.log) · [Static checks](evidence/check_static.log)

To rebuild the stand-alone manuscript, run pdfLaTeX twice on the source. It needs no external figures or bibliography file. The PDF checksum identifies the supplied binary. A locally generated PDF can have a different timestamp or font subset.

## Review request

Please independently check the source inventories, the bounds and signs at the two cuts, the offset in the lag-two sum, strict separation from independent fair trials, the cubic quantifiers and the transported meter. Inspect the counterexamples before extending any physical interpretation. Record any new review against the exact published commit and the package manifest.
