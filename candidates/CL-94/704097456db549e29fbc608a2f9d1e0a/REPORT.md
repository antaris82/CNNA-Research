# CL-94 / EW-O2: A common reference clock for two adjacent-foil families

## Statement and scope

For each real reference parameter t ≥ 0 take Nₙ = chordClock(t,n), the natural floor of t/cₙ for the existing positive chord cₙ. For any cofinal reindexing m: ℕ → ℕ with (n+2)/(m(n)+2) → ω, the same count Nₙ yields the doubled word phase −4Nₙaₘ → −ωt. On the transported actual Ω chart the corresponding signed read with 2Nₙ steps converges to oscillatorX(z,ωt). With the source sign convention the reindexed phase minus the reference phase tends to (1−ω)t. The theorem quantifies over each Ω root p, admissible child sequence and fixed complex chart state z. The reference clock and comparison parameter are conventions, not physical time or a synchronizing interaction.

Reserved base: 872226b34bd6deb8abb0f1c88e330bfae1291608. Lean v4.35.0, existing classical Mathlib bridge.

## Reuse and dependencies

FoilChordClock provides chord, chord_pos, chord_tends_zero, chord_clock_bracket, chord_scaled and chord_angle_limit. FoilClassicalFlow provides adjacentHalfAngle, adjacent_scaled_angle, adjacentResponse_even_power and limitFlow. FoilRegionalLimit gives base_read_exact on the transported Ω chart; FoilSemiclassicalOscillator gives oscillatorX as the real part of limitFlow. The source clock-flow theorem only treats the same n for clock and response. The oscillator draft for EW-O2 was reused, with concrete cofinality/rate cases, actual read statements and relative phase completed in the candidate.

## Derivation and countercheck

Squeeze Nₙcₙ between t−cₙ and t. Factor 4aₘ/cₙ as (4(m+2)aₘ/((n+2)cₙ))((n+2)/(m+2)); the first factor tends to one by the source limits, transported along cofinal m. Multiply the limits and take the negative. Pass the phase limit through complex exponential, multiplication by z, and real part. Subtract the reference phase to obtain the relative phase. At t=0 the clock issues zero ticks. For m=n+1 the ratio equals 1−1/(n+3), with limit 1; for m=2n+2 it is identically 1/2, so the two equal-time limits cannot in general be identified (z=1, t=π gives −1 versus 0). This control distinguishes a common count from independent time reparametrizations.

## Primary sources

NIST Digital Library of Mathematical Functions, §4.24(i), Eq. 4.24.7, https://dlmf.nist.gov/4.24.E7, gives the local inverse-sine series and in particular its unit linear coefficient. This checks only the elementary small-angle ingredient behind the reused classical source limit. The actual Ω read, reference clock and comparison of two index families are supplied by the Lean definitions and proofs, not imported from the reference.

## Implementation and build evidence

CommonReferenceClock.lean; see build.log and axioms.log. The first attempt to invoke Lean was made before the source import artifacts were built and returned missing FoilSemiclassicalOscillator.olean; it is not evidence against the candidate. The relevant build and the isolated candidate replay are recorded separately.

## Result and remaining obligations

The common-reference-clock comparison and the requested equal-rate and half-rate examples are covered in the isolated classical layer. No new blocking mathematical obligation was identified within EW-O2. A genuinely shared microscopic update schedule, joint dynamics on one carrier, physical-time identification and any Lorentz interpretation are not claimed. CL-95 is a separate actual common-word investigation, not a prerequisite for this comparison.

## Integration and paper placement

After independent review, place the module in CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate, importing the two named sources; keep the native Ω import graph unchanged. Add to Paper E's oscillator comparison as a classical theorem, not an assertion of physical synchronization. No production integration is performed by this candidate.
