# Can an arbitrary number of turns at one star rescue a continuous clock?

[PowerReverseDraft.lean](PowerReverseDraft.lean) · [PairLimitsDraft.lean](PairLimitsDraft.lean) · [PowerLimitDraft.lean](PowerLimitDraft.lean) · [Shared assumptions](LIMIT.md)

At stage $j$ choose **one** node $a_j$ and **one** pair of arities $q_j\le m_j$. Let $A_j$ be its turn transported to the fixed comparison pin, raised to **any** finite power $r_j$. Only $q_j\to\infty$ is required of the scales. Each stage can make different choices. We test every operator on the same named real Ω energy completion $H$.

**Theorem.** If $A_j$ converges strongly to $V$ on $H$, then $V^2=I$. In particular, increasing $r_j$ up to or beyond the phase scale of a moving pair of modes does not produce a nontrivial divisible family of strong limits in this class.

## Why the estimate survives arbitrary powers

1. **Exact reversal at the selected node.** Let $C=2E-I$ be the child reflection. Since $W=(2D-I)C$, it satisfies $CWC=W^{-1}$. On every edge leaving the selected node, $C$ acts by $-1$. Consequently for any two unit edges $e,f$ in that row and any power $r$,
   $$
   \langle W^r e,f\rangle=\langle e,W^r f\rangle .
   $$
   The theorem `PowerReverse.power_symmetry` proves this after transport. It is a statement about matrix entries on that row. The range of the row need not be invariant.
2. **All other rows.** For a fixed edge $e$ leaving $u$, the [off-root estimate](OTHER.md) controls $A_j e-e$ independently of $r_j$ whenever $a_j\ne u$. If there is no index after which $a_j=u$ forever, strong convergence forces $Ve=e$ by `fixed_if`. In the native proof a strictly positive discrepancy would force every sufficiently late selected root to equal $u$.
3. **Symmetry on edges.** The limit preserves the pairing by `PairLimits.pair`, proved by polarization and strong convergence of energies. If either of two edges is fixed by $V$, pairing preservation gives $\langle Ve,f\rangle=\langle e,Vf\rangle$. Otherwise a presumed inequality contradicts step 2 unless one can reduce to both eventual root conditions. Under those conditions the sources coincide and step 1 applies on a tail. `symmetric_edges` reasons under negation and uses the stability of equality of native reals. It does not decide the infinite schedule.
4. **Extension to all inputs.** Pairing preservation implies linearity. Extend symmetry first over finite edge sums and then over the canonical packets approximating any $x\in H$. For every fixed edge $e$, `test` gives $\langle Vx,e\rangle=\langle x,Ve\rangle$. Hence
   $$
   \langle V^2x,e\rangle=\langle Vx,Ve\rangle=\langle x,e\rangle.
   $$
   Theorem `involutive` concludes by edge-coordinate extensionality. No inverse of the strong limit was assumed.

## Scope of the time obstruction

Suppose each proposed $T_t$ is realized as such a strong limit, and for each $t$ there is some $s$ with $T_t=T_s\circ T_s$. The schedules can depend on the time label. Then `divisible` gives $T_t=I$ for every $t$. A real-parameter evolution with the composition law satisfies the factorization at $s=t/2$. This implication requires neither continuity nor a spectral hypothesis.

The [tracked two-mode phase](../selection/LIMIT.md) compares changing preparations and changing partners. A nontrivial rotation in those coordinates does not imply strong convergence on all fixed vectors of $H$. This theorem imposes **no length bound** for one repeated star. For genuinely mixed words the [separate bound](WORDLIMIT.md) still requires a vanishing ratio of squared length to minimum arity. Weak limits, compressed dynamics, different carriers and longer mixed words are outside this conclusion.
