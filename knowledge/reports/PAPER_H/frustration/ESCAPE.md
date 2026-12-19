# Every finite family has a common unit state

[FiniteEscapeDraft.lean](FiniteEscapeDraft.lean) · namespace `LocalStar.Rootless.FiniteEscape` · imports [FrontierDraft](../reactivation/FrontierDraft.lean) and [PairLimitsDraft](../reactivation/PairLimitsDraft.lean).

Fix the comparison pin $p$. At stage $n$ take the native outward anchor $A_n=\mathrm{p3dotOut}(n)$ with root $a_n$. Let $v_n$ be the oriented unit edge at the **parent** of $a_n$, with outgoing label zero, represented on the same completed energy carrier. The choice of this edge is an explicit test. Its energy is exactly one.

## Exact finite compatibility

For every finite list of roots $L$ there is $k$ so that for all $n\ge k$, all $u\in L$, all arity indices $b,m$ and every power $r$,

$$
P_{u,b+2}v_n=0,\qquad W_{u,b+2,m+2}v_n=v_n,
\qquad W_{u,b+2,m+2}^{r}v_n=v_n.
$$

Here $P$ denotes the anchored sector projection. $W$ is the native child-then-parent turn rebased to $p$. The claims include every finite power at each selected star. Thus any finite product of those operations fixes the same input. A finite list of adjacent tests may include both endpoints of every pair.

The proof of `finite_avoidance` combines the eventual cover of each root by the outward anchors with a finite maximum of thresholds. Once $u$ lies below $a_n$, a path from $u$ to the parent of $a_n$ would put that parent inside its own child's cone. This is impossible in Ω. The source of the chosen edge therefore lies outside each selected cone. The native [off-root identity](../reactivation/OTHER.md) gives exact fixation at every arity. Theorems `outside`, `tail` and `finite` establish the stated quantifiers.

This witness has no response on the tested projections. It is allowed on the full unit sphere. A requirement of nonzero local excitation, a fixed preparation, or a tightness condition on the tested states would change the admissible set.

## What becomes of the witnesses?

For every fixed vector $x$, theorem `read_bound` gives

$$
|\langle x,v_n\rangle|^2\leq \|x-P_{A_n}x\|^2.
$$

Indeed $v_n$ is invisible to its own outward anchor. Self-adjointness moves that projection onto the test edge, and Cauchy–Schwarz bounds the remaining pairing. The native outward energy modulus at precision $2k$ gives the pairing bound at precision $k$. Theorem `weak` proves $\langle x,v_n\rangle\to0$ for every fixed $x$. This is weak convergence in the sense of the energy pairing.

Theorem `no_strong_subsequence` rules out a strong limit along **any** sequence of indices tending to infinity. Such a limit $x$ would have $\langle x,x\rangle=0$ by the weak test and $\langle x,x\rangle=1$ by strong energy continuity.

Thus a preparation can satisfy an arbitrarily large finite set of tests by moving out of view. Finite compatibility alone does not supply a unit solution on all of Ω. These statements also leave open the lower bound of a specified infinite aggregate of discrepancies, which would require its own weights and topology.
