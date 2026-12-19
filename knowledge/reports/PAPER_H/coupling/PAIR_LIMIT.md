# What can two neighboring stars do on the fixed carrier?

**Analytical result.** Use the real edge Hilbert realization in [MIX](../transport/MIX.md), with one comparison pin throughout. Fix adjacent sites $u$ and $v=u\cdot j$. A trial is **any finite word** of native turns $W_a(p,m)$ at these two sites, with $m\ge p\ge q$. Let $q\to\infty$. The length, order, number of switches and widths may vary arbitrarily. No uniformity in moving edge labels is assumed.

## Exact classification

On the following four orthogonal coordinate spaces the possible weak operator limits have precisely the indicated form.

| Space | Limiting operator |
|---|---|
| Edge $u\to v$ | $A I$ |
| Other edges leaving $u$ | $B I$ |
| Edges leaving $v$ | $C I$ |
| All other edges | $I$ |

Every triple $(A,B,C)\in[-1,1]^3$ occurs. The strong limits are exactly the eight triples of signs. Thus even unlimited interleaving and adaptive stopping on these sites cannot produce a real strong time evolution with $T_t=T_{t/2}^2$ other than the identity, when the result is a family of linear strong operator limits. All three diagonal readings may nevertheless vary in the weak limit. A strict contraction records loss from fixed coordinates while the full norm stays constant.

### Necessity

For a fixed edge $g=(a,i)$ with $a\ne u,v$ outside the cone at $u$, every turn fixes it. Inside that cone both sites are either strict ancestors of $a$ or have disjoint cones from $a$. Thus $y=P(a,q)g$ is fixed by **all** letters once $q$ exceeds the fixed path and edge labels. This follows from [nestedness and common fixation](../reactivation/OTHER.md) and support. By the [edge residual](../reactivation/ROOT.md) the whole word $U$ satisfies
$$
\|Ug-g\|\le 2\|g-y\|=2\sqrt{1-(1-1/q)^2}.
$$

At $u$ permute the first $q$ child subtrees fixing $j$. At $v$ permute the first $q$ child subtrees freely. Both actions commute with every letter. Indeed the permutation preserves the admitted prefix at every width, the sector balance equations, and the child projection sum. It fixes both addressed sites. This is the restricted symmetry used in [DIAGONAL](../passages/DIAGONAL.md), now applied to the **whole interleaved word**. No symmetry of the scheduling algorithm is required.

For distinct edges on the two addressed rows, move a $v$ edge while fixing the other edge if one lies at $v$. Otherwise move an unmarked $u$ edge while fixing the other. The orbit has at least $q-2$ elements once both labels and $j$ are admitted. Equal entries in one row or column of an orthogonal operator have absolute value at most $1/\sqrt{q-2}$ by Bessel's inequality for $q>2$. Entries involving the other rows tend to zero off the diagonal by the previous estimate and orthogonality. Transitivity forces a common diagonal for each class. [Edge density](../reactivation/LIFT.md) extends convergence from matrix entries to the weak operator topology. Strong limits preserve norms, and conversely convergence of a unit diagonal reading to a sign gives norm convergence on that unit. Density then gives strong convergence.

### Attaining all three readings

Only two successive width pairs are needed. Write $W=W_u(q,q+1)$, $V=W_v(q+1,q+2)$ and $\epsilon_q=2\arcsin(1/q)$. With the rightmost turn first use
$$
U_q=V^t W^s V W^r,
$$
where $r,s,t$ are nonnegative even integers with $r\epsilon_q\to\alpha$, $s\epsilon_q\to\beta$, $t\epsilon_{q+1}\to\gamma$ modulo $2\pi$. Rounding fixed nonnegative representatives to nearest even counts suffices. The construction permits a return to the smaller width.

For each fixed $e_i=(u,i)$ write $f_i=(u\cdot i,q)$ for the fresh edge. By the orthonormal plane calculation in [MIX §2](../transport/MIX.md), the two axes differ from $-e_i,-f_i$ by $O(q^{-1/2})$. Hence on these two units an even power $W^r$ agrees with the rotation of angle $-r\epsilon_q$ to that accuracy, uniformly in the power. The intervening $V$ fixes $e_i$ and every $f_i$ except $f_j$, on which it acts as minus identity to $O(q^{-1/2})$ by the admitted root formula. The final $V^t$ fixes every $e_i$. Reflection of the second axis reverses one angle, so the two upper readings tend to
$$
A=\cos(\alpha-\beta),\qquad B=\cos(\alpha+\beta).
$$
For each fixed lower outgoing edge, the two upper powers fix it to $O(q^{-1/2})$ by [OtherPower](../reactivation/OTHER.md), and the intervening $V$ negates it to the same accuracy. The final lower power therefore gives $C=-\cos\gamma$. The error estimate uses just four isometric blocks on these test vectors. Choosing $\alpha=(\arccos A+\arccos B)/2$, $\beta=(\arccos B-\arccos A)/2$ modulo $2\pi$, and $\gamma=\arccos(-C)$ proves sufficiency. These are externally chosen counts.

### Semigroup test

Suppose these **linear weak limits** form a weakly continuous semigroup $T_t$ for $t\ge0$, with $T_0=I$. On each of the three variable classes the scalar reading $d$ is continuous, $d(0)=1$, $d(t+s)=d(t)d(s)$ and $|d(t)|\le1$. Since $d(t)=d(t/2)^2$ and zeros would propagate to arbitrarily small positive times, $d(t)>0$. Taking the continuous additive logarithm gives
$$
(A(t),B(t),C(t))=(e^{-\lambda_A t},e^{-\lambda_B t},e^{-\lambda_C t}),\qquad \lambda_A,\lambda_B,\lambda_C\ge0 .
$$
The construction above attains every such triple **pointwise in time** by external angle prescriptions. It does not show that the words are prefixes of one history, or that running one block repeatedly realizes the semigroup. A two-sided group of such contractions forces all three rates to vanish.

## What additional addresses can change

For any **fixed finite** address set $S$, the topmost addressed vertices have disjoint cones. Each word acts separately there and fixes all edges outside. In each cone take the union of paths from its topmost address to all other addresses in it. A necessary condition for a nonzero limiting off-diagonal entry is that **both edges lie on that union within the same cone**.

Indeed, an edge outside the union leads to no address. If the other edge is below it, use the deeper edge instead, which also leads to no address. At the chosen source permute the first $q$ children while fixing the branches leading to addressed sites and, if needed, the branch leading to the other edge. The orbit has size at least $q-|S|-1$ for large $q$. The same Bessel estimate applies. In particular a connected set of neighboring sites needs at least three sites for transfer. Three suffice under external control by [MIX](../transport/MIX.md), which uses the two edge sources and their selected children. The test leaves a path of length two or more between **nonadjacent** addresses as an exception.

### A cost for leaving a gap

For two sites $u$ strictly above $v$, consider a path edge $g=(a,i)$ with $u$ strictly above $a$, and $v$ at distance $h\ge1$ below $a$. Let $b$ count maximal lower-site blocks and let $M$ be the maximum width in the trial, with $M=q$ allowed. Put $\rho=1-1/q$. The common upper proxy $y=P(a,q)g$ has restriction $\rho^2 q^{1-h}R_v(q)$ below $v$, where $R_v(k)$ splits one unit of incoming flow uniformly over the $k$-ary cone at $v$. This follows from the [contrast drops](../transport/MIX.md). Every lower block fixes $R_v(M)$ because its drops are constant on admitted levels, so they pair to zero with every balanced sector at $v$ and every admitted child sector. The [radial Gram formula](../transport/FINITE.md) and telescoping against $y$ give
$$
\|Ug-g\|\le 2\sqrt{1-\rho^2}
+2 b\rho^2 q^{1-h}\sqrt{\frac1{q-1}-\frac1{M-1}} .
$$
Thus a nonvanishing effect on that edge needs at least order $q^{h-1/2}$ lower blocks along a subsequence, or order $q^h$ if $M-q$ stays bounded. These are necessary bounds. They provide no protocol attaining transfer across a gap.

## Feedback and scope

If the schedule depends on the state, each realized finite word still obeys the bounds. For a fixed preparation $x$, take a subsequence on which the three bounded representative diagonal entries of its realized words converge. Its weak output must be of the displayed form applied to $x$. A norm limit forces the active coefficients to be signs on every occupied class, by preservation of the norm. Hence any norm-continuous fixed-input limiting trajectory starting at $x$ is constant, even without linearity, as its possible values form a finite set. The same conclusion holds for preparations $x_q\to x$ in norm, since for each realized word $\|U_q x_q-U_q x\|=\|x_q-x\|$ even if that word was selected using $x_q$. No such conclusion follows here for a general moving preparation with no norm limit. In particular it leaves the [two-frequency read](../transport/JOINT.md) and finite-window reactivation intact. It gives no outcome rule, distribution of records or physical time scale.

[The control](pair_limit.py) uses the finite radial Gram implementation of [grid.py](../passages/grid.py). These checks concern finite examples. The operator-limit arguments above are analytical.
