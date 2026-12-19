# Two adjacent stars produce a three-coordinate rotation

This analytical result uses the native star turns and the single-edge calculation in [CLOCK.md](CLOCK.md). It is conditional on a prescribed alternating sequence of double turns at the two stars. No separate Lean proof of this limit is claimed.

## How the coordinates meet

Fix $u,i$ and $v=u\cdot i$. Use upper and lower stars $(u,q,m)$ and $(v,m,l)$, with $i<q<m<l$, on the same real carrier. Use subscripts 0 and 1 on $D,E,W,\mu$ for their respective quantities. Set $\alpha=4\arcsin\sqrt{\mu_0}$, $\beta=4\arcsin\sqrt{\mu_1}$, and use $x,H,K,A$ from the upper star in CLOCK.md. In particular $x=e_{u,i}$. Let $V_1$ be the visible span of the $m$ root contrasts at $v$.

The lower cut $D_1$ is one orthogonal summand of $E_0$. By [StarCompression.one_column and gain_eq](../local_global/StarCompressionDraft.lean),
$$
\|D_1K\|^2=\|D_1 w_i\|^2/\mu_0=\rho_q.
$$
By [StarOverlap.residual_orthogonal and visible_fraction](../local_global/StarOverlapDraft.lean), the projection of $D_1K$ onto $V_1$ has squared norm $\rho_q^2$. Call its normalized direction $c$. It follows that
$$
\|K-c\|^2=2/q,\qquad \|H-x\|^2=2(1-\sqrt A).
$$
This shared coordinate is derived from the two projections. Define
$$
t=\frac{\mu_1 c-E_1 c}{\sqrt{\mu_1(1-\mu_1)}} .
$$
By [StarCompression](../local_global/STAR.md), $c,t$ are orthonormal, $D_1t=0$ and $W_1^2$ rotates $(c,t)$ through $-\beta$ with the positive rotation sending the first axis towards the second. Both coordinates are supported in the cone at $v$. By [OtherRoot.outside_fixed](../reactivation/OtherRootDraft.lean), $W_1x=x$. Thus $J=(x,c,t)$ is an isometry from real three-space and $W_1^2J=J R_{23}(-\beta)$ with the other axis fixed.

## Why the third coordinate stays controlled

Sibling disjointness and $D_1t=0$ imply $E_0t=0$. Also $t$ is orthogonal to the entire outgoing edge row at $u$. Let $V_0$ be the upper visible span. For $z=\sum a_jw_j$ in $V_0$ take $\sum a_j=0$, possible by the [vanishing sum of all contrasts](../../../../PHASE_III/Phase3_0212/C103Frame.lean). The simplex Gram gives $\|z\|^2=\sum a_j^2/\rho_q$, and [StarOverlap.edge_read](../local_global/StarOverlapDraft.lean) gives root row entries $-a_j$ on admitted edges and zero elsewhere by omission. Therefore
$$
\|\Pi_u (I-E_0)z\|^2=\rho_q\|z\|^2,\quad
\|(I-E_0)z\|^2=(1-\mu_0)\|z\|^2 .
$$
The ratio is $\rho_m$. Hence the projection of $t$ onto $(I-E_0)V_0$ has norm at most $1/\sqrt m$, by testing unit vectors of this space against $t$ after removing their root row. The projection of $t$ onto $E_0V_0$ vanishes.

On the orthogonal complement of $V_0+E_0V_0$, the displacement $W_0^2-I$ vanishes. Indeed $D_0 E_0(I-D_0)$ has range in $V_0$ by [crossing_span](../local_global/CrossingSpanDraft.lean), and its adjoint $(I-D_0)E_0 D_0$ has range in $(I-D_0)E_0 V_0\subseteq V_0+E_0V_0$ since it kills $V_0^\perp$. Both operators thus kill the stated complement. Their difference is $(W_0-W_0^{-1})/4$ by [StarBound.turn_gap](../selection/StarBoundDraft.lean). The full displacement has norm at most $2\sin(\alpha/2)\le\alpha$ by `full_bound` there. This yields
$$
\|(W_0^2-I)t\|\le\alpha/\sqrt m .
$$

## A schedule and its continuous comparison

Write $J_2=(x,c)$, $B=(H,K)$. Subtract the exact identity for $B$ from the desired one for $J_2$, comparing **increments**. Then
$$
\|W_0^2 J_2-J_2R_{12}(-\alpha)\|
\le\big(\|W_0^2-I\|+\|R_{12}(-\alpha)-I\|\big)\|J_2-B\|
=O(\alpha/\sqrt q)
$$
where $R_{12}$ acts in two dimensions here. The same estimate holds in three dimensions by the bound on $t$. If $U=W_1^2 W_0^2$, orthogonality and telescoping give
$$
\|U^n J-J(R_{23}(-\beta)R_{12}(-\alpha))^n\|
=O(n\alpha/\sqrt q).
$$
Suppose $q\to\infty$, $\beta/\alpha\to r<\infty$, $n\alpha\to s$. Equivalently one can use the calibrated upper chord $n\Delta\to s$ of CLOCK.md. With $G_{ij}$ the infinitesimal positive rotation from $i$ to $j$, the comparison tends to $\exp(-s(G_{12}+rG_{23}))$. Indeed the single product differs from $\exp(-\alpha G_{12}-\beta G_{23})$ by $O((\alpha+\beta)^2)$ from the exponential series, so the error after $n$ factors tends to zero. This proves an evolving comparison in the moving chart, and an actual fixed-edge response
$$
\langle x,U^n x\rangle\longrightarrow
\frac{r^2+\cos(s\sqrt{1+r^2})}{1+r^2}.
$$

## Consecutive arities and a moving destination

With $m=q+1$, $l=q+2$, the ratio tends to one. At $s=\pi/\sqrt2$ the limiting rotation sends the first axis to the third. Consequently $\|U^n x-t\|\to0$ for this choice of scaled counts. One can identify the destination more closely. In this case $c$ is the **negative** of the lower visible mode $w'_q$ on the unique new label $q$, since the sum of all old modes is $-w'_q$ by the zero-sum identity. Thus $t$ differs by vanishing norm from $K'=E_1 w'_q/\sqrt{\mu_1}$, since $\langle t,K'\rangle=\sqrt{1-\mu_1}$. Applying the same visible projection identity to $K'$ at $v\cdot q$ gives distance $\sqrt{2/m}$ from the negative of that node's mode at the new label $m$. That negative mode has pairing $\rho_l$ with $e_{v\cdot q,m}$ by the root projection formula. Hence
$$
\|U^n e_{u,i}-e_{(u\cdot i)\cdot q,\,q+1}\|\longrightarrow0.
$$
The estimates are independent of the particular admitted labels. At this phase the entire unit of squared signed half-discrepancy reaches an edge whose position changes with resolution. The destination edges for strictly increasing $q$ are mutually orthogonal. Their weak limit is zero, so a nonzero strong limit on the original carrier cannot hold there. This is a set of separately run finite histories, each with fixed arities during execution. Neither a rule to advance arities along one history nor a preference for this schedule or a physical second follows.
