# Finite compatibility does not give a common unit preparation

[GlobalConflictDraft.lean](GlobalConflictDraft.lean) · [EscapingAgreementDraft.lean](EscapingAgreementDraft.lean) · [finite witnesses](ESCAPE.md) · [previous large-view limits](../reactivation/README.md)

## A specific global question

Fix a pin $p$ on the full named real Ω energy completion. The arities $q_n=b_n+2$, $d_n=m_n+2$, $h_n=l_n+2$ satisfy $q_n\le d_n\le h_n$ and $q_n\to\infty$. The arities specify views. The underlying nodes and their outgoing labels are retained. The same three sequences are used at every site. For each node $v$ let $u$ be its parent and put

$$
T_n=W_{u,q_n,d_n}^3,\qquad S_n=W_{v,d_n,h_n}^3,\qquad P_n=D_{v,d_n}.
$$

Here $W$ is the [rebased individual turn](../reactivation/README.md) at the indicated node and $D$ is the cut projection. Once the incoming label of $v$ lies below $q_n$, $P_n$ is a child summand at the upper star as well as the lower star's own cut. Every fixed site eventually qualifies. We **test** three turns on each side. The special resonances at $2\to3\to9$ give no reason to assume exact resonance at these increasing arities.

We ask for equality $P_nT_n x_n=P_nS_n x_n$ on each admitted pair, starting both alternatives from the same preparation. Such equality would be necessary if two prescriptions for simultaneous regional output were restrictions of a single output with that shared reading. It is an extra demand. A sequence of turns need not satisfy it.

## A surviving difference on every fixed row

For the outgoing edge unit $e_{v,c}$ and $x_n\to x$ in energy norm, `GlobalConflict.limit` gives

$$
\delta_n(v,c)=\langle P_nT_n x_n,e_{v,c}\rangle-\langle P_nS_n x_n,e_{v,c}\rangle
\longrightarrow 2\langle x,e_{v,c}\rangle .
$$

The cut test tends to the edge unit itself (`projection`). The single-turn limit from `Frontier.fixed_root` reverses the outgoing row of its own root. Isometry controls moving inputs (`varying`) and allows three successive turns (`cube_limit`). The upper root differs from $v$, so this row retains its sign for $T_n$ and changes sign for $S_n$. Self-adjointness moves the common cut onto the test vector (`read`).

* `Compatible` requires only $\delta_n(v,c)\to0$ for every **fixed** $v,c$. Under strong convergence this is equivalent to $x=0$ by `zero_iff`, using separation by all edge coordinates.
* `ExactRead` demands exact projected equality at every admitted comparison. This implies `Compatible`. A single fixed preparation satisfying it is zero (`only_zero`). No compatible sequence of units has a strong limit under the growth hypotheses (`no_unit_limit`).
* `doubled_child` replaces $S_n$ by $S_n^2$ while leaving $T_n$ unchanged. Each tested difference now tends to zero because the second sign reversal restores the row. This control gives neither finite equality nor agreement in norm of the entire projected outputs. It does not select six turns.

## The limiting discrepancy recovers the full input energy

There is a quantitative result under the same growth and strong convergence hypotheses. First take the limit $d(e)=\lim_n\delta_n(v,c)$ separately at every oriented edge $e=(v,c)$. Then aggregate by the existing energy convention, counting each edge once. Theorems `total` and `unit_total` give

$$
\sup_{A\ \mathrm{finite}}\ \sum_{e\in A}\left(\frac{d(e)}2\right)^2=\mathcal E(x).
$$

The supremum is over finite edge sets, represented by lists without repetitions. The factor $1/2$ gives the scalar contrast used in the two-target compromise. The proof uses the coordinate limit above. Each half-discrepancy is exactly the [potential drop](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G593HaarFiniteEdgeProjection.lean) of $x$ on that edge. Thus `LimitSamples` is the same sample set used by [`omegaHaarCompletion_energy_exact`](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G549HaarCompletionEnergyAlgebra.lean). Its least upper bound is already known constructively.

This quantity is one for **every** fixed unit preparation. Consequently minimizing this particular total on the unit sphere cannot distinguish preparations. It also cannot distinguish energy-preserving updates when evaluated on their outputs. The spatial distribution can differ even when the totals coincide. We neither interchange the limit and the supremum nor assert an identity for a sum of the entire finite-cut vector norms.

## How finite solutions escape

`EscapingAgreement.Meets` tests one site for **all** three arity parameters, even without ordering or admission. The [escaping edge](ESCAPE.md) is eventually outside both cones of each fixed pair. It is then fixed by both turns. For every finite list of sites one tail works for the entire list (`finite_tail`). Thus each finite family admits a common unit even under this stronger test, while the weaker global `ExactRead` has no fixed unit along growing views (`finite_vs_all`).

The same explicit sequence witnesses `Compatible` without strong convergence. Its energy stays one, all fixed pairings tend to zero and it has no strongly convergent subsequence (`escape`). Its finite readings can vanish simply because the test regions miss the state. This is a distinction between quantifiers and modes of convergence. It does not require an appeal to a change of logical axioms.

## When incompatibility has no positive lower bound

Let $J$ be nonnegative and let each $R_j$ vanish whenever its finite list of sites satisfies `Meets`. Suppose for each dyadic tolerance $\epsilon_k$ there exists $j$ such that
$$
J(x)\le R_j(x)+\epsilon_k\qquad\text{for every unit }x.
$$
This is the one-sided uniform bound of `LocalApproximants`. Along the escaping units $J$ tends to zero by `tend_zero`. If $J(x)=0$ implies `Meets` at all sites, `no_minimum` excludes a minimizing unit. An attained minimum would have value zero and violate the global result. Theorem `nonuniform` rules out such approximants for $J=\mathcal E$. The escaping units would force its constant value one to tend to zero. This explains why the exact total above and an arbitrarily small cost under the approximation hypothesis are consistent. The choice of an aggregation as a physical law remains open.
