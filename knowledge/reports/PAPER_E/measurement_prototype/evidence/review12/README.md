# Author checks of the finite source extension

[Toolchain](toolchain.log) · [Build](build.log) · [Axioms](axioms.log) · [Kernel replay](kernel.log) · [Proof map](../../source12/README.md) · [Independent reviews requested](../../REVIEW12.md)

On Lean 4.35.0 the [extension replay](../../replay.py) recompiled each of the 46 added modules with warnings treated as errors in a temporary directory, audited every declaration assigned to those modules and ran leanchecker on each module. This import order gave 2,675 declarations and 420 theorem constants including generated ones. The axiom sets are subsets of propext and Quot.sound. The extra endpoint probes include the operator, excitation, reconstruction, timing, fixed-gain and non-isometry statements. This is author verification, not a reviewer signature.

The 266 earlier study modules match [the parent](https://github.com/antaris82/CNNA-Research/commit/9948788ee6ed6ad0f4003a832e8e01fe1333ecfe) byte for byte. Their objects and upstream objects were reused on LEAN_PATH. The pinned project and upstream source lists were checked. Use **--extension-only** for this procedure at this revision. The default [checkout instructions](../../README.md#reproduce-from-a-checkout) request a fresh replay of the larger package. The prior [Review 11 logs](../review11/README.md) describe their own revision.

| Finite check | Log | Scope |
|---|---|---|
| [Uniform, interrupted and depleted source](../../source12/check_source.py) | [source.log](source.log) | Exact two-component arithmetic and the binary values of the controlled update on the specified examples |
| [Pilot](../../source12/check_pilot.py) | [pilot.log](pilot.log) | Exact integer recurrence and rational bounds, 30,001 raw slots. The smallest integer gains apply to the minimal prefixes ending with the indicated number of positives. |
| [Clock and calibration controls](../../source12/check_clocks.py) | [clocks.log](clocks.log) | Enclosure and finite margin checks, perturbed monitor readings, aggregate-rate comparison |
| [Source trace](../../source12/figure.py) | [Embedded in LaTeX](../../CNNA_Two_Channel_Measurement_Prototype.tex) | Exact signed pilot coefficients before graphical rounding. The arrow directions are plotted numerically. |

Use **python3 -B check_review12.py** at the study root. The scripts use the Python standard library. The source checks do not run the full energy completion numerically. No experimental time tags were available or fitted.
