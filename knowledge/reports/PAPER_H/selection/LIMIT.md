# Which clock survives a change of view?

This is an analytical interpretation of the native [sharp bounds](BOUND.md), [fixed-stride limits](TAIL.md) and [outward history theorem](HISTORY.md). The trigonometric substitutions, scaling examples and continuity test below are separate real calculations.

## A fixed root with an active mode followed through changing arities

Let $q<m$, $\mu=(m-q)/(q(m-1))$, and $\epsilon=2\arcsin\sqrt{\mu}$. At a fixed pin, choose a unit visible contrast $v$ for each arity and its normalized hidden partner. These test vectors can change with $q$. On the active plane, $B(v,Wv)=2\mu-1$ and the second-order recurrence has coefficient $4\mu-2$. Therefore

$$
B(v,W^r v)=\cos(r(\pi-\epsilon))=(-1)^r\cos(r\epsilon),
\qquad L_r=\sin^2(r\epsilon).
$$

For the second equality use $4\mu-2=2\cos(\pi-\epsilon)$ and $4\mu(1-\mu)=\sin^2\epsilon$ in [the hidden read recurrence](BOUND.md). The squared minimax error on the unit ball when using only the current parent observation is exactly $L_r$. The upper bound follows from projecting the initial input once and evolving it. The lower bound follows from the two opposite hidden unit inputs. The error concerns vector readings in the energy metric.

* Every fixed $r$ has vanishing hidden error as $q\to\infty$, uniformly in the target $m>q$. Three loses any distinction on this criterion. On the active mode an odd stride tends to a sign reversal while every fixed even stride tends to identity on the whole carrier. The former claim only compares moving modes.
* Restrict to even $r$ and choose $r\epsilon\to t$ by rounding $t/\epsilon$ to the nearest even integer. The scalar response tends to $\cos t$, the worst squared error to $\sin^2 t$. The two-coordinate rotation retains a phase that a single parent reading discards. At $t=\pi/2$ that discarded signal can have unit energy.
* An integer stride sequence is not an intrinsic time calibration. For $m=q+1$, $\mu=q^{-2}$ and $r\sim tq/2$ for $t>0$. For $m=2q$, $\mu=(2q-1)^{-1}$ and $r\sim t\sqrt{q/2}$. The rates follow from $\arcsin s/s\to1$. These schedules give different turn counts for the same proposed phase.

A stronger conditional test follows from the identity $B(v,W^rv)^2+L_r=1$. Suppose every proposed time in a connected interval containing zero admits both a limiting scalar response on the tracked contrasts and vanishing worst-case prediction error from one parent reading. If that scalar response is continuous and starts at $+1$, it stays $+1$ throughout the interval. This argument only rules out a varying scalar response of this kind. It leaves open a changed observation family, prepared hidden data, memory, or a weaker topology.

## Outward motion of the observation point

On the specific cofinal sequence `p3dotOut` the root itself moves. [The late-word result](HISTORY.md) removes every upper bound on the number of turns for **fixed inputs**, including arbitrary products of eligible later turns. Exact preservation of old projections explains why following a moving hidden partner in the first test can reveal a large effect without violating strong return in the second. A fixed pin used for comparison is distinct from the varying root of the local star.

## Interfaces to physical time

A finite word order determines which intermediate changes can be missed. At the first interface an observer would need a refinement-compatible choice of preparations, observables and clock comparisons retaining a nontrivial signal. At the second, a classical limit requires control of states, products, brackets and time evolution in a prescribed limit, as in [the separate oscillator comparison](../OSCILLATOR.md). Strong convergence of tail words to identity is neither of those constructions. A common relativistic time would additionally require a compatible spacetime translation action, a time orientation and a positive-energy condition on the relevant representation. No such input is inferred here. The exact equality of two different intermediate observations [in the ternary example](ANGLE.md) is a concrete loss of temporal resolution. The model still contains both intervening steps.
