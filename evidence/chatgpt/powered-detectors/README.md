# Two powered detectors on Ω

The English discussion is in [Powered.md](Powered.md). The reference source is e4e493e4e2f9b28cd6b573a761a396b6d101062a. The two additions to the earlier [pulse discussion](../transient-conversion/Pulse.md) concern cross talk and simultaneous arrival. They apply to the earlier shared reflection.

## Reproduction

Use Lean 4.35.0 at the repository root. The following commands build only the required native imports and copy the review files to an isolated directory. No files from another evidence branch are needed.

```bash
set -eu
lake build +Phase3_0264.ContactTreeN:olean +Phase3_0173.GenesisLateralCaptureLaws:olean
export LEAN_PATH="$PWD/.lake/build/lib/lean"
tmpdir=$(mktemp -d)
cp evidence/chatgpt/powered-detectors/* "$tmpdir/"
cd "$tmpdir"
export LEAN_PATH="$LEAN_PATH:$PWD"
bash verify.sh
bash mutate.sh
```

## Proof map

* pin, distinct, basis, gram and orth give twelve concrete child regions and the modes used on each. The two arms have identical contact laws. No relation between their incident amplitudes is assumed.
* skew, generator, midpoint and uniqueLaw derive the allowable generator and solve the time-symmetric exchange. The choice of a bilinear generator, the symmetric rule and the coupling scale are hypotheses. matched checks the optical rotation. exchange relates the supply rotation on the actual state to the normalized equation.
* energy is a statement on every initial vector and every unary time. away, inject, supply, incoming and outgoing give the exact observations of the joint dynamics. balance includes a possible external disturbance. external proves that a quiet material mode passes such a disturbance without drawing from the supply.
* Prepared specifies the currently relevant coordinates. absorb, fire, effectiveLaw and debit separate the two transfers. gain and exampleGain give strict amplification. silent, unfunded, exhausted, cleared, noEcho, passage and delay distinguish zero input, lack of funding, absence of later illumination and travel of the earlier outputs.
* both constructs a simultaneous preparation in one space. double, isolated and equalArms test the outcome claim directly. Equality of energies concerns real modes. No identification of a squared reading with a discrete count has been made.

## Independent controls

The sparse calculation uses exact fractions and solves the implicit equations by elimination. It compares both detector orders, delayed pulses and disturbances on the line. It covers the observed modes only. A single shift brings in light and transports the spent amplitude away. No field amplitude is counted twice.

The previous shared contact gives (1,−2,−2) for (3,0,0). Delaying the exterior input in the cancellation example separates (2,−2,0) from (−2,−2,1). The additive dark-reserve bound follows directly by projecting the additive decomposition at the same time. It does not apply to the state-dependent step here.

A different proposal uses a single reserve visited in a chosen order. At equal incident energies its release fractions are 8/9 and 8/81, leaving 1/81. Repeating the same cycle multiplies both cumulative releases by the same geometric sum. Their ratio stays 9 to 1. The checks include 50 cycle lengths. This comparison concerns the reduced ordered model only. The two independent supplies above have no such ordering bias.

## Local verification

The target was built with Lean 4.35.0 and warnings treated as errors. The run used native dependencies cached at d78726ea42cc091791aaee126b2063b10414bc37. The Lean source trees Foundation, GlobalOmega, Interfaces, LocalStars, PHASE_II and PHASE_III were compared with the reference source and matched. Missing dependencies were compiled from the reference tree, including both direct imports. This is a targeted verification. It makes no claim of a clean repository-wide build.

The 59 named theorems are included in 78 named axiom profiles. Of these, 58 used propext and Quot.sound, ten used Quot.sound alone and ten used neither. Kernel replay relative to the two imports accepted 168 of 168 new declarations with no exclusions. The exact sparse controls checked 40,131 updates in both orders.

Two negative controls failed as expected. Replacing the material control with constant one broke supplyOne. Setting the optical coupling to zero broke injectOne. The third mutation repeats one arm and omits the other. It was still running when the results were recorded and is excluded from the count. Inspect diagnostics before classifying a failed run. A resource limit alone cannot establish rejection.
