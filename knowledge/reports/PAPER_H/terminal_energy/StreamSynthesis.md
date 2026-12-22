# Which infinite inlet histories occur on the named Ω carrier?

This unsealed ChatGPT study addresses the prescribed inlet problem in CL-283 and the minimal preparation energy for a prescribed full inlet, related to CL-285. Its only direct import is `SixArmDecision`. It keeps the exact six-arm frame and coordinate definitions used there.

## Exact constructive criterion

Fix a pin p, a six-arm site c and an arbitrary native active pair x. Let a be a stream of pairs of native reals. Write

$$
I_n=\sum_{j<n}|a_j|^2.
$$

`CNNA.StreamSynthesis.realization_iff` proves that a state on the named Ω energy completion with bank x, inlet a and blank old tape exists if and only if both of the following data exist.

1. One sequence of pairs of Cauchy representatives names all the coordinates of a at once.
2. The real prefix energies admit a modulus μ. For all k and all m,n at least μ(k), one has $I_m\leq I_n+2^{-k}$.

Both conditions follow from any actual state, even with arbitrary old tape, by `admissible_inlet`. They are also sufficient to prepare a blank-tape realization. The formulation does not silently select countably many representatives of quotient reals or infer a modulus from a bounded monotone sequence. Index zero is the slot entering the next collision. It is distinct from the old tape.

## Construction and error

Let $P_n$ be the exact finite preparation from `SixArmBudget.preparePrefix`. Its cross pairing with every state matching x and the first n inlet entries is $|x|^2+I_n$. Consequently, for $m\geq n$,

$$
\|P_m-P_n\|^2=I_m-I_n .
$$

The single coordinate name sequence supplies explicit representatives for the entire sequence of finite preparations via native named scale and sum. A representative of the fixed bank preparation is needed only once. The existing theorem `omegaHaarCompletion_complete_of_named` then yields strong convergence. Each fixed bank, tape and inlet probe is eventually constant on the preparations. Passing to the limit by `p3g_pair_eventually_constant` proves all requested readings. The argument does not assume the existence of the sought state.

For the resulting y, with $I=\lim I_n$, `tail_identity` and `exact_modulus` give

$$
\|y-P_n\|^2+I_n=I,\qquad
n\geq\mu(k)\Longrightarrow \|y-P_n\|^2\leq 2^{-k}.
$$

The same modulus applies to the **squared** energy distance. The existence of I follows from the actual inlet theorem after reconstruction.

## Unique least energy

`unique_minimal_synthesis` proves $\|y\|^2=|x|^2+I$. For every other state z with the same bank and inlet, including those with arbitrary old tape, the exact identity

$$
\|z-P_n\|^2+|x|^2+I_n=\|z\|^2
$$

implies $\|y\|^2\leq\|z\|^2$. Equality implies that the same preparations converge to z, hence z equals y by uniqueness of the strong limit. The result characterizes the minimal representative. It neither asserts that every representation is unique nor settles a prescribed nonblank two-sided history or the directional dark-channel minimization in CL-285.

## Evidence

Lean 4.35.0, warnings as errors, successful kernel replay with `leanchecker -v StreamSynthesis`. All 17 theorem queries report only `propext` and `Quot.sound`. The module has no new axioms or choice hypothesis. The companion files record author-side tests. Independent candidate review and integration remain separate.
