# Can an independent reservoir implement the H15 source switch?

**Result.** In the orthogonal input and output model below, a common pairing-preserving step cannot reproduce even the two late-rail intensities of `Live14Device` for two equally loaded starts that differ only in pilot phase. This holds for every fixed additional reservoir state, regardless of its energy. The comparison tests a law across initial states. It does not exclude a representation of one prescribed trajectory.

All theorem names below are in `CNNA.PaperEUnit.Source`. Write $D(a)=a_1^2+a_2^2$ for the squared norm of a real amplitude pair.

## Two different comparisons

1. **One run.** `Unit15SPilot` obtains the first four dark tests and the positive test at index 4 from the existing pilot dynamics. The normalized pilot vectors $p_i$ follow the oscillator recurrence with $c=-3/4$. Thus $\langle p_1,p_4\rangle=4c^3-3c=9/16$ and $\|p_1-p_4\|^2=7/8$ (`cosine3`, `chord`). For $n>4$, $K\ge0$ and $K\,\mathrm{stimulus}(4)\ge1$, `Unit15SOrbit.actual` identifies both pilots in the original drained run. Its work vector at returns 1 and 4 is exactly the same loaded `PaperESource.start` in both cases. The emitted pairs are zero and $q$. The monitor histories and remaining ready stocks differ at these returns.
2. **Two preparations.** `Unit15SLook.loaded` replaces only the initial pilot by $p_1$ or $p_4$. Both starts have the same work vector, the same $n>0$ ready elements and empty histories (`same_load`). `equations` derives the first contacts from the actual bias, lamp and switch at the two pilot positions. Under the same two inequalities on $K$, the newest monitor and outgoing pair are $(\mathrm{Ready},0)$ and $(\mathrm{Record},q)$. No external switching bit is supplied. For $n>4$ the existing finite-horizon gain bound suffices (`selected`).

Only the second comparison fixes the entire auxiliary input. No step of the obstruction identifies the histories of the first comparison.

## What a common operator must preserve

`Unit15SMetric.Extension` gives the hypotheses explicitly. The entrance pairing is the orthogonal sum of pilot, work vector, one ready element and all remaining degrees of freedom. The map preserves pairings of **different** inputs as well as individual squared norms. The exit pairing splits into the observed pairing and a residual pairing of nonnegative squared differences. The outgoing residual is otherwise unrestricted. Neither surjectivity nor a dimension bound is used.

For auxiliary inputs $i,j$, define $R=\|i-j\|^2$ using the reservoir pairing. Subtraction of the four pairing identities cancels all common inputs (`input_sq`, `exact_distance`). For visible outputs $z_1,z_4$,

$$
\|z_1-z_4\|^2+\|\Delta_{\rm residual}\|^2=\tfrac78+R.
$$

This identity gives `contraction` and applies to any common number of steps by `Unit15SPassive.powers`. A fixed additional input has $R=0$ pointwise. $R$ measures distinguishability of input states in the given normalization, not energy spent during operation.

## Quantitative tests

For general $q$, reproducing the signed packet requires $D(q)\le 7/8+R$ (`Unit15SBound.packet_bound`). For the actual `ideal` input $q=(1,-1)$ the following are separate necessary conditions.

| Required outputs | Squared separation forced by the switch | Lower bound on $R$ | Theorem |
|---|---:|---:|---|
| Signed packet alone | $2$ | $9/8$ | `minimum` |
| Newest monitor and signed packet in orthogonal summands | $4+2$ | $41/8$ | `combined_minimum` |
| Only the two intensities of the late rail | $9/8$ | $1/4$ | `rail_bound` |

The monitor contribution is $4$ because Ready and Record are orthogonal with squared norm $2$ each (`ready_sq`). The bounds do not assert existence at equality.

`Unit15SDevice.phased` implements the second comparison on the full device. Its phase-zero instance is the original initialization by definitional equality (`usual`). Under the unchanged `PaperELive.advance`, the loaded source reaches the last divider position (`at_divider`). After `divider b` steps the two age-zero rails are the actual `writePair` outputs (`early_at`, `late_at`). The late rail has squared norm $0$ or $2(3/4)^2=9/8$ (`late_weight`, `Unit15SPassive.targets`). This is an internal buffer immediately after injection. No detection or propagation time is inferred. Matching these two intensities already fixes the squared output difference because the zero-intensity pair vanishes. The candidate may change the bright orientation, the entire monitor output and all unobserved components. `no_independent_rail` still excludes a common fixed auxiliary input.

## Tolerance and scope

With a fixed reservoir let $a,b$ be candidate readouts for $p_1,p_4$ at any common iterate. For $e=1/8$, `Unit15SRobust.moduli` expands

$$
e(1-e)D(b)+D(a-e b)=e D(a-b)+(1-e)D(a).
$$

Since $D(a-b)\le7/8$, positivity implies $D(b)\le 1+8D(a)$ (`tolerance`). Maintaining $D(b)\ge9/8$ forces $D(a)\ge1/64$ (`leakage`). These are deterministic model bounds, without detector noise assumptions.

The argument applies when the observed signal is a component of the stated orthogonal pairing. A correlated preparation, a different entrance geometry, a state-dependent interaction or a nonlinear readout need separate analysis. A tensor-product encoding need not obey the entrance identity. A statistical mixture is not identified with a single fixed auxiliary input. The result concerns this switch under the specified representation and gives no general impossibility theorem for photodetection.
