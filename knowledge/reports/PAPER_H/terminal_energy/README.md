# Which Ω preparations lead to a finite protected majority?

See the [joint overview](OVERVIEW.md) for the scope of the results.

The six-arm step yields terminal scores for every actual named Ω-energy state and every specified unit rotor. The existence of those limits and a vanishing energy reserve do **not** force a strict gap. A robust finite majority exists exactly when the two terminal scores are strictly apart.

These are unsealed ChatGPT studies for the existing research catalogue. They supplement the accepted source base and preserve all current claims, sealed candidates and review decisions. Reuse in a candidate must retain proof authorship. None of the files registers a productive Lean module or certifies an independent review.

## Why the input class matters

1. **Arbitrary actual input.** [SixArmDecision](SixArmDecision.md) proves convergence of the incoming energy sum and drainage of the active plus future-input reserve. The two score limits sum to the initial active energy plus total inlet energy. They count newly protected packets. The previously stored tape is excluded. [NamedCertificate](NamedCertificate.md) gives an equivalent finite certificate using a named upper bound on the remaining inlet. The criterion requires a positive strict comparison, which can fail at equality.
2. **No incoming energy.** For a unit initial bank and the native rotor at fixed arity, every signed terminal gap g with (1 + 3r)g² ≤ 1 − r occurs, where r is the survival fraction. Both terminal scores (1 ± g)/2 remain positive. [QuietStudies](QuietStudies.md) constructs a tie and nearby perturbations of either sign. No common finite deadline works even on preparations that eventually fire. Universal decision for this class has the logical strength of LPO. The maximum absolute gap tends to zero as arity increases.
3. **Changing the arriving packets.** [PulseComparison](PulseComparison.md) proves that a unit initial bank followed by two zero arrivals suffices for a positive floor on each protected score and their product, irrespective of later inputs. With one controlled first arrival and an appropriate initial bank direction, all normalized splits are attainable from the first tick. Two three-packet preparations keep even the *initial bank pair* fixed and agree on every instantaneous active, incoming and outgoing energy, yet finish in opposite exclusive registers. Scalar energy histories alone cannot recover the outcome.

## Minimum energy to suppress one channel

For a fixed native rotor with coordinates (a, β), let x be the initial bank, P = x₁ + x₂, Q = x₁ − x₂ and r = a². To keep the negative-axis coordinate of **every** emitted packet at zero, the minimum total incoming energy I satisfies

    2r I = a² (aP − βQ)² + Q².

The proof first writes the one-step cost identity as an equality plus a squared deviation. It then uses the derived vanishing of the terminal cost for every actual input to give the lower bound. Equality requires the deviation to vanish at each tick. The optimal recurrence defines all incoming pairs, and the synthesis theorem constructs a single initial Ω state realizing that sequence. The remaining inlet energy after n steps is exactly rⁿ I. [DarkThreshold.feasible_iff](DarkThreshold.lean) proves both directions for every budget B. A named realization exists under cap B exactly when the displayed right-hand side is at most 2r B. [DarkGram](DarkGram.md) expresses the same minimum as the quadratic form of the inverse quiet plus-score Gram matrix minus the identity. Neither conclusion derives spontaneous selection of an optimal preparation.

## How the proof obligations fit together

| Existing task | Main sources | Result and boundary |
|---|---|---|
| CL-283 | [SixArmBudget](SixArmBudget.md), [StreamSynthesis](StreamSynthesis.md) | Finite realization, exact energy balance and a necessary and sufficient condition for prescribing the entire inlet with a fixed bank and blank old tape. Infinite synthesis uses a simultaneous sequence of coordinate names and a Cauchy modulus for prefix energies. The least-energy representative is unique. An arbitrary pre-existing two-sided tape is a separate question. |
| CL-284 | [PulseComparison](PulseComparison.md) | Opposite persistent scores at identical three-component energy histories and an all-horizon lower bound after two quiet arrivals. These are preparation-dependent outcomes. |
| CL-285 | [FiniteGain](FiniteGain.md), [DarkCost and DarkPath](DarkCost.md), [DarkLimit](DarkLimit.md), [DarkFeedback](DarkFeedback.md) | After any common prefix, the exact reachable bank at M > 0 steps under inlet energy cap e is the closed disk of squared radius (1 − rᴹ)e around the quiet continuation. Endpoint cancellation allows earlier nonzero emissions. For a dark negative axis at all ticks, [DarkTerminal](DarkTerminal.lean) gives a sharp lower bound and equality criterion. DarkFeedback constructs a minimizing state on the named carrier with an exact tail. The corresponding budget threshold and inverse Gram formula appear above. Selection of a channel remains open. |
| CL-286 | [QuietStudies](QuietStudies.md), [TerminalScale](TerminalScale.lean), [AdjacentBeat](AdjacentBeat.md), [AdjacentOmega](AdjacentOmega.md) | For the fixed native rotor, the absolute terminal gap is at most 4/P for P = b + 2, uniformly over normalized phases. Its squared maximum times P² tends to 4. The oriented adjacent-arity rotor ratio has limiting signed gap 2/5 on the same initial unit pair (1,0) and long windows. Replacing the default rotor by this ratio changes the dynamics. |
| CL-288 | [RealProtectedDecision](RealProtectedDecision.md), [SixArmDecision](SixArmDecision.md), [NamedCertificate](NamedCertificate.md), [QuietStudies](QuietStudies.md) | Finite certification, logical reductions and counterexamples on actual paths. The sealed candidate d69e0f5aee214f4da4c0463446bb014c retains its own review process. |
| CL-295, interfaces to CL-291 and CL-297 | [ContactTreeN](ContactTreeN.md) | Native crossing and reversible contact conditional on the specified grid and matching. Intrinsic rule selection and full exterior localization remain open. |
| CR-chatgpt-03c95fa560124b98bd1ca98438c00f83 | [Preparation](Preparation.md) | Conditional source preparation and survival. An autonomous preparation class and a physical particle count remain open. |

An energy lead, occupation of only one account and an individual measurement event are different claims. The results here establish no probability law, detector event or intrinsic choice of the physical dynamics.

## Evidence and chronology

The reports on individual modules record each original author run and its then-current assumptions. Their historical descriptions of outstanding work are superseded in the following respects.

- [StreamSynthesis](StreamSynthesis.md) addresses the prescribed infinite inlet left open by SixArmBudget and SixArmDecision. [FiniteGain](FiniteGain.md) treats the sharp finite-window budget left open by the elementary prefix balance.
- The abstract ledger study left transfer to actual Ω paths open. SixArmDecision, NamedCertificate and the quiet studies supply that transfer under the specified hypotheses. They do not identify the earliest physical detection time.
- DarkTerminal and DarkFeedback address the negative-axis infinite-budget question left open by the earlier finite gain report. AdjacentBeat and AdjacentOmega supply the neighboring-phase limit missing from the fixed-rotor analysis.
- The parent integration described as awaiting review in Preparation was subsequently closed on main at aae9b914. The source-restricted study remains a separate task.

For the combined check, use [sources.txt](sources.txt), [Audit.lean.txt](Audit.lean.txt), [joint_replay.log](joint_replay.log) and [joint_axioms.log](joint_axioms.log). The directory [evidence](evidence/) retains the individual author logs. Paths and hashes in historical attachments refer to those original workspaces. The historical SixArmBudget dependencies log records an initial missing MomentGap import followed by the corrected order. The combined replay includes that dependency before FixedLimit. Audit harnesses and helper scripts are inert text attachments.

## Replay

Run the following at the project root using the pinned Lean 4.35.0 toolchain. The output path must be unused. If the matching native dependency cache already exists, omit the Lake command.

```bash
lake --wfail --fail-fast build +Phase3_0250.CL160NativeOutletLimit +Phase3_0250.CL160NativeO6Concurrent +Rootless_Global.G639HaarAmbientRotation +Phase3_0255.CR20b40093PrefixRadius +Phase3_0255.CR20b40093RealAnalyzer +TreeAnalysis.ApartnessStrength +TreeAnalysis.CompletenessStrength +TreeAnalysis.RationalOrder
bash knowledge/reports/PAPER_H/terminal_energy/replay.sh.txt "$PWD" /tmp/cnna-terminal-fresh
```

The replay checks and rebuilds the registered C109Main source separately. It verifies source digests for fourteen existing support modules from relational_motion/src and 23 local studies, recompiles all 37 unsealed modules with warnings as errors, and runs Leanchecker on each. It then imports the studies together and checks 374 distinct public theorem queries. The combined run used the native dependency cache on revision 9378bafa7686e3db20ae2101076f839ccfcc6ef4. This describes the isolated study replay. The project-wide build and candidate approval processes are separate.
