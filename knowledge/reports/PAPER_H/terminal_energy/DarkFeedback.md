# CL-285 · Attaining the infinite dark-channel cost on the named Ω carrier

This unsealed study completes the existence side of the all-tick negative-axis dark-channel problem for the fixed native six-arm rotor. The Lean source DarkFeedback.lean uses DarkPath, DarkLimit and StreamSynthesis. Throughout, D is squared norm, a = cl104A b > 0, q = cl104Beta b and r = a². The bank state z has unnormalized axes P = z₁ + z₂ and Q = z₁ − z₂.

## How the optimal inlet is constructed

Prescribe the incoming pair w by its two axes

    w₁ + w₂ = q (aP − qQ),
    w₁ − w₂ = −qQ/a.

The second equation makes the outgoing negative-axis coordinate qQ + a(w₁ − w₂) vanish. The first equation makes the nonnegative Bellman residual exactly zero. The strictly positive native a admits a constructive inverse. The update of the next bank is the original collision with the actual native rotor. The recurrence specifies a stream from the initial bank alone and can be evaluated before the run. There is no new external physical controller or conditional change of the autonomous step.

A single set of scalar representatives of the initial bank, the rotor, the inverse and the half is enough. The recursive functions ctlName, loopName and signal explicitly produce representatives for every tick. No arbitrary sequence of independently chosen representatives is used.

## Exact realization and tail

The theorem geometric gives cost(zₙ) = rⁿ cost(z₀). Writing Iₙ for the cumulative incoming energy through n ticks, finite_budget proves the existence of a nonnegative I satisfying

    2r I = cost(z₀),     Iₙ + rⁿ I = I.

The exact remainder rⁿ I yields a Cauchy modulus delay(b,t,k) for any native bound I ≤ natR t. Together with the joint representatives this verifies the hypotheses of StreamSynthesis.synthesis. Its limit realizes the full infinite stream on a named Ω state y, preserving the initial bank and giving an initially blank tape.

The theorem omega_attained proves for each initial bank that just such a state exists with every negative-axis pulse zero, bias zero at every step, incoming total I, the exact prefix identity and full initial energy ‖y‖² = D(z₀) + I. Combined with the DarkTerminal lower-bound theorem, this establishes attainment at the sharp minimum in this specified dark direction. It does not assert that generic states are dark, that Ω selects this preparation, that both possible records become exclusive in every run or that a Born law follows. Directional matrix identification and symmetry transfers require separate arguments.

Lean 4.35.0 with warnings as errors and leanchecker replay passed. All eight public statements depend only on propext and Quot.sound. This is author-side formal evidence awaiting the repository review process.
