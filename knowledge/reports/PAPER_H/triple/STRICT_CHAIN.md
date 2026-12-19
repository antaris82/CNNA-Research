# A fixed chain with three strictly increasing width pairs can rotate its two inner edges

This is an analytical construction in the real Hilbert realization. Fix $v=u\cdot i$, $w=v\cdot j$ and the actual oriented edge units $e=(u,i)$ and $f=(v,j)$. Use only the three native turns
$$
W_0=W_u(q,m),\qquad W_1=W_v(m,l),\qquad W_2=W_w(l,h),
\qquad (m,l,h)=(q+1,q+2,q+3)
$$
with $q>\max(i,j,1)$. Within each run these width pairs never change. The sequence may return to the upper star after visiting a lower one. No separation of the widths by different powers of $q$ is needed here.

There is a single repeated block of positive turns at each $q$ whose powers approach rotation on the fixed pair, in **operator norm** and uniformly on bounded nonnegative time intervals at block endpoints. The choice of block is external. It has no test for which neighbor asks to run. The construction tests what these three sites can do before requiring an autonomous selection rule.

## 1. Exact generator identity

Write $J(a,b)x=b\langle a,x\rangle-a\langle b,x\rangle$. By [the active-plane calculation](../transport/CLOCK.md) and [the full double-turn reduction](../transport/JOINT.md),
$$
W_0^2=\exp(-\alpha A),\quad W_1^2=\exp(-\beta B),\quad W_2^2=\exp(-\gamma C),
\qquad (\alpha,\beta,\gamma)=4(\arcsin(1/q),\arcsin(1/m),\arcsin(1/l)).
$$
The generators have norm one. At each site the generator takes every $H$ axis to the corresponding $K$ axis, takes $K$ to $-H$ and kills the inactive complement. For a visible unit contrast $z$ at width $p$ and child sum $E$, these axes are $H=-(I-E)z/\sqrt{1-p^{-2}}$, $K=pEz$. In particular the unnormalized skew $DE-ED$ equals $\sqrt{\mu(1-\mu)}$ times that generator, $\mu=1/p^2$. The inactive complement contributes zero because $D,E$ commute there.

Use $H,K$ for the selected upper axes, $H',K'$ for the middle axes selected by $j$. For the pair $A,B$ the frame of JOINT is $(H,K,c,t)$, with $c$ the negative of the middle contrast on the fresh label $q$ and $t=Bc$. Its sole nonzero mixed pairing is $\langle K,c\rangle=\rho=(q-1)/q$. For $B,C$ use $(H',K',c',t')$ in the same convention, with $c'$ the negative of the last contrast on the fresh label $m$, $t'=Cc'$, and $\langle K',c'\rangle=\sigma=(m-1)/m$.

For either adjacent pair the commutator acts only on its four-space. Indeed each space reduces its two generators by JOINT. All remaining upper active planes are perpendicular to the entire lower active space by the single-column overlap there. Thus on the complement the two generators have orthogonal active ranges. This also applies to the commutator of their exponentials.

For clarity, the complete table of cross pairings from the first frame to the second is below. Put $b=\sqrt{1-m^{-2}}$, $a=\sqrt{1-q^{-2}}$.

| | $H'$ | $K'$ | $c'$ | $t'$ |
|---|---:|---:|---:|---:|
| $H$ | $0$ | $0$ | $-\rho/(am^2)$ | $0$ |
| $K$ | $-\rho b/q$ | $\rho/(qm)$ | $\rho/m^2$ | $0$ |
| $c$ | $-b/q$ | $1/(qm)$ | $1/m^2$ | $0$ |
| $t$ | $-1/(qm)$ | $-b/q$ | $-b\sigma/q$ | $0$ |

To check the first two columns, $c$ pairs to $1/q$ with the visible middle mode at $j$ by the simplex Gram rule. Its projections onto $H',K'$ follow from the visible decomposition, and $t=Bc$. The first two rows follow from the projection of $H,K$ onto the middle active space. The projection of $c'$ onto that same space is $\sigma K'$ and $t'$ is perpendicular to it.

For the remaining entries let $R_x(k)$ be the unit radial continuation below node $x$ from [FINITE](../transport/FINITE.md). On the cone below $v$ the upper visible contrast is $-\rho R_v(q)$. The projection onto width $m$ there sends $R_v(q)$ to $R_v(q)-R_v(m)$. Thus below $w$, $H$ restricts to $\rho R_w(m)/(am)$ and $K$ to $-\rho(R_w(q)-(q/m)R_w(m))$. For $k=q,m$, $\langle R_w(k),c'\rangle=-1/m$ by the [contrast drops](../transport/MIX.md). Also $R_w(k)-R_w(l)$ lies in the last base sector and $R_w(l)$ pairs to zero with $t'$ by uniformity over admitted branches and the zero sum of its contrast coefficients. This gives the table. In particular every cross entry is $O(q^{-1})$. This entrywise statement does not require the two frames to be well conditioned.

Use Lie brackets $[X,Y]=XY-YX$ and the identity $[X,J(y,z)]=J(Xy,z)+J(y,Xz)$ for skew $X$. Set
$$
P=[A,B]=-\rho J(H,t),\quad R=[B,C]=-\sigma J(H',t'),
\quad Q=[B,R]=-\sigma J(K',t').
$$
Since $H\perp K',t'$ and $t\perp t'$, the only contributing pairing in $[P,Q]$ is $\langle t,K'\rangle=-b/q$. Consequently
$$
[P,Q]=\frac{\rho\sigma b}{q}J(H,t'),\qquad
[R,[P,Q]]=\kappa J(H,H'),\qquad
\kappa=\frac{\rho\sigma^2 b}{q}.
$$
The axes $H,H'$ are orthonormal. Their distances to $e,f$ respectively are $O(q^{-1/2})$ by [CLOCK](../transport/CLOCK.md). The last bracket therefore selects the two fixed edge coordinates in the limit, without identifying any fresh label with a fixed one.

## 2. A repeated word and its error

Now use the **group** commutator $\{X,Y\}=XYX^{-1}Y^{-1}$, with the rightmost map acting first. Put $U=W_0^2$, $V=W_1^2$, $Z=W_2^2$ and set
$$
P_* = \{U,V\},\qquad R_*=\{V,Z\},\qquad Q_*=\{V,R_*\},
\qquad D_* = \{R_*,\{P_*,Q_*\}\}.
$$
Then in operator norm
$$
D_*=I-\delta_q J(H,H')+O(q^{-9}),\qquad
\delta_q=\alpha\beta^4\gamma^2\kappa\sim 4^7/q^8.
$$

A usual total-degree estimate alone would lose the leading coefficient because $\kappa$ tends to zero. Here is the extra estimate. Write $\epsilon=1/q$. Each of $P_*-I,R_*-I,Q_*-I$ is a sum of rank-one terms in its own four-frame, with respective leading parts $\alpha\beta P,\beta\gamma R,-\beta^2\gamma Q$ and sums of absolute remainder coefficients $O(\epsilon^3),O(\epsilon^3),O(\epsilon^4)$. Indeed the pair reduction allows the two exponentials on the four-space to be replaced by the two individual plane rotations extended by identity. This replacement preserves the commutator on the entire carrier. For $Q_*$ the conjugation by $V$ similarly uses only its selected plane on the second four-space. The exponential series and the formula
$$
\{X,Y\}-I=[X-I,Y-I]X^{-1}Y^{-1}
$$
give the stated orders in frame coefficients. Multiplication of rank-one terms uses only inner products of unit vectors, of modulus at most one. Every product across the two frames gains a further $O(\epsilon)$ by the table. Hence
$$
\{P_*,Q_*\}-I=-\alpha\beta^3\gamma[P,Q]+O(\epsilon^7).
$$
The leading term here has order six. Commuting once more with $R_*$ gives the claimed order-eight term and order-nine error. No inverse of a degenerating Gram matrix is used.

## 3. Positive powers and a single execution

The expanded block has 64 letters among $U,V,Z$ and their inverses. For each distinct double turn $X$ replace $X^{-1}$ by $X^{n-1}$, where $n$ is the **first** positive integer satisfying
$$
2-2\cos(n\theta_X)\le q^{-18}
$$
for its own double-turn angle. This is a finite rational recurrence since $\cos\theta_X=1-8p^{-2}(1-p^{-2})$. Pigeonholing $\lceil 2\pi q^9\rceil+1$ multiples of the angle on a circle gives $n=O(q^9)$. The error is at most $q^{-9}$ in operator norm on the whole carrier, including the inactive complement. Telescoping the 64 isometries preserves the stated order-nine error. This defines one positive block $D_q$ from the widths alone. The accuracy exponent is a design choice.

For the actual displacement $d_q=\|D_q e-e\|$ one has $d_q/\delta_q\to1$. Therefore, uniformly for $0\le t\le T$,
$$
D_q^{\lfloor t/d_q\rfloor}\ \longrightarrow\ \exp(-tJ(e,f))
$$
in operator norm. Indeed compare the block first with $\exp(-\delta_q J(H,H'))$, accumulating $O_T(q^{-1})$ error by telescoping over $O_T(q^8)$ blocks. Replacing the two axes and the sampled angle in the final exponential costs $o(1)$. Each block preserves distances, so its repeated action has constant consecutive displacement on this initial state. The same execution also gives the corresponding interval limits by subtracting the two endpoint counts.

Only four consecutive widths are used, with $O_T(q^{17})$ individual turns as a coarse upper bound. This estimate concerns existence. The return search can be expensive. The convergence concerns observations at whole blocks. Individual turns need not be small, and a response is not known to organize itself into this word. Reversing the outer commutator reverses the limiting sense. The result gives no preferred direction, history, physical duration or measurement outcome.

[Exact controls](strict_chain.py) compare the bracket against the ungrouped radial projection matrices on five finite chains. They use the rational generators $DE-ED$ and unnormalized axes $D e-E D e$ and $D'f-E'D'f$. The multiplier in these coordinates is $\sigma\mu\nu^2(1-\nu)^2\xi(1-\xi)$ for $\mu=q^{-2},\ \nu=m^{-2},\ \xi=l^{-2}$. These controls test the identity in section 1. They do not execute the growing positive-power search or certify the limiting argument in Lean.
