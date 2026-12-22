# What does the six-arm Ω step determine?

**Paper H research note, 22 December 2026.** The results below use the native two-dimensional active bank, the six-arm shift, the specified unit turn and the two protected packet scores. A physical instrument, a frequency law and an intrinsic choice of reference remain additional questions. These are unsealed author studies. The [module map and replay instructions](README.md) give the proof boundaries.

## From admissible preparation to a finite certificate

For a fixed pin, frame and width, give an initial active pair and specify the stream of arriving coordinate pairs. [StreamSynthesis](StreamSynthesis.md) proves the exact existence criterion on the named Ω carrier. The pairs need simultaneous Cauchy representatives and a modulus for convergence of their squared-norm sums. The construction permits blank old storage, gives the exact truncation error and minimizes the total energy uniquely. This result preserves the distinction between an arbitrary family of representatives and an actual jointly named sequence.

For any actual state and unit turn let I be the sum of incoming squared norms, Iₙ the sum through the first n arrivals and xₙ the active bank. Then [SixArmDecision](SixArmDecision.md) gives

$$
K_n=\|x_n\|^2+I-I_n\to0,\qquad L_n+R_n+K_n=\|x_0\|^2+I=L_\infty+R_\infty .
$$

The two protected scores count newly emitted packets. Old tape and unrelated modes are not charged to them. A finite strict majority protected against **every** allocation of the remaining budget is equivalent to strict terminal apartness. A sufficient certificate for a known positive lower gap δ is 2Kₙ<δ. The sharp factor two refers to this information model. An actual future is one continuation and the test need not be the earliest possible prediction of that continuation.

## A phase-sensitive obstruction

For empty arrival and a unit bank the native fixed rotor gives

$$
g=L_\infty-R_\infty,\qquad (1+3r)g^2\le 1-r,\qquad r=a^2\in(0,1).
$$

[QuietTerminal](QuietTerminal.lean) attains every value including zero. [QuietStability](QuietStability.lean) gives preparations with both signs arbitrarily near one tie in the actual Ω-energy norm. [QuietHorizon](QuietHorizon.lean) shows that even preparations guaranteed to fire have no common deadline. [QuietDecisionLogic](QuietDecisionLogic.lean) proves that a universal classification into a tie or eventual certification has the strength of LPO. Converting a negated tie into a finite witness has the strength of Markov's principle. Neither is assumed. The individual criterion uses a positive witness.

With growing arity P, the fixed-rotor terminal difference is bounded by 4/P for every initial unit phase. The exact squared maximum multiplied by P² tends to 4. In contrast, the actual ratio of adjacent rotors gives a different large-window law. For the same initial bank (1,0) and the same long window the limits are (1/2,1/2) for the native turn and (7/10,3/10) for the oriented adjacent turn. [AdjacentOmega](AdjacentOmega.md) distinguishes the two experiments. The latter uses a specified phase reference. Its selection and a universal bias across preparations have not been derived.

Two quiet arrivals already protect a positive floor on both scores even against subsequent incoming energy. [PulseComparison](PulseComparison.md) also constructs two histories with the same initial pair and the same scalar energy histories but opposite exclusive records. The one-packet control reaching any split in a single tick instead varies the bank direction at fixed bank energy. These are different quantifiers.

## Two different energy costs

1. **Reach a target bank after M further steps.** The squared distance from the free continuation cannot exceed (1−rᴹ) times the incoming energy. Every point in this disk is reachable. The least energy to reach zero at M>0 is rᴹ‖x‖²/(1−rᴹ). See [FiniteGain](FiniteGain.md).
2. **Keep the minus channel dark on every tick.** For the native rotor (a,β), let X=x₁+x₂ and Y=x₁−x₂. The sharp required incoming budget B satisfies

$$
2r B\ \ge\ a^2(aX-\beta Y)^2+Y^2.
$$

[DarkThreshold.feasible_iff](DarkThreshold.lean) is the joint native necessary-and-sufficient statement. [DarkCost](DarkCost.md) and [DarkFeedback](DarkFeedback.md) give the error identity, the equality criterion on the whole trajectory and an actual minimizing named input. The trajectory can be prepared in advance. A coherent intervention with this cost is possible, but the result gives no mechanism selecting it from less specific initial data.

## Evidence and remaining work

The [independent arithmetic script](energy_checks.py.txt) evaluates the original collision in exact pairs of rationals u+vβ with β²=1−r. Run it with Python 3 and compare [the recorded output](energy_checks.log). The check covers 600 histories and 5,400 finite steps. It includes a deviation on the third tick for which the scaled cost residual rises by 1/9. It tests the finite identities and the inverse Gram quadratic form. The infinite claims rely on the explicit convergence proofs.

| Catalogue task | Evidence here | Remaining boundary |
|---|---|---|
| CL-283 | Exact admissible incoming histories and energy-minimal synthesis, current and stored readouts | Keep simultaneous naming and the tail modulus explicit during independent review. |
| CL-284 | Common-history obstruction, persistence and two-tick lower bounds on actual packets | A physical event rule cannot be inferred from scalar energy history alone. |
| CL-285 | Exact finite reachability and all-time dark-minus optimization | The finite-window directional comparison and asymptotic discussion in the cost note include analytic steps. |
| CL-286 | Native oriented adjacent denominator, finite fixed-rotor bounds and limiting comparison | A prescribed reference has not been selected dynamically. The general offset comparison remains analytic. |
| CL-288 | Constructive full-inlet transfer, positive gap, no uniform deadline and precise logical reductions | Supplements the existing sealed candidate. A non-author must review that candidate separately. |
| CL-295 | Native conditional control-product contact | The selection of the trigger and unrestricted post-contact localization remain open. |
| CR-chatgpt-03c95fa560124b98bd1ca98438c00f83 | [Source preparation](Preparation.md) and controlled survival | Autonomous admissibility, independent protected count and single-event physics remain open. |

The author tests here give no independent acceptance, production registration of these studies or paper release. The separate CL-241 integration has its own receipt and build evidence.
