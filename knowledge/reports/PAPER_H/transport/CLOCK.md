# Can a single fixed edge tell time?

Analytical deduction on the real Ω energy completion. The new conclusions below have no separate Lean certificate. The selection of repeated turns at one fixed root is part of the experiment.

## Exact signal without a moving preparation

Fix an outgoing unit edge $x=e_{u,i}$. Keep the input and comparison edge fixed through refinement. For $i<q<m$, $q\ge2$, take the parent cut $D$ at $u$, the sum $E$ of its admitted child cuts at arity $m$ and the turn $W=(2D-I)(2E-I)$. Put
$$
\rho_j=1-1/j,\quad \mu=\frac{m-q}{q(m-1)},\quad
A=\frac{\rho_q^2}{1-\mu}=\rho_q\rho_m,\quad
\alpha=4\arcsin\sqrt\mu .
$$
For each finite stage we read $a_r=\langle x,W^{2r}x\rangle$ on the unperturbed orbit. This is the signed half-discrepancy on the fixed edge in the sense of [GlobalConflict.limit](../frustration/GlobalConflictDraft.lean), with the discrepancy experiment taken to its limit **for each given state first**. It is also directly the edge coordinate. Measuring the squared contribution alone loses its sign.

Let $w_i$ be the unit R249 root mode, $g=Dx$. The identities $Ex=0$, $g=-\rho_q w_i$, $D E g=\mu g$ are respectively [RootLayer.star_root](../reactivation/RootLayerDraft.lean), [StarOverlap.edge_projection](../local_global/StarOverlapDraft.lean) and [StarCompression.full_column](../local_global/StarCompressionDraft.lean). Define
$$
H=-\frac{(I-E)w_i}{\sqrt{1-\mu}},\qquad K=\frac{Ew_i}{\sqrt\mu}.
$$
These are orthonormal. Their plane is invariant because $D H=-\sqrt{1-\mu}\,w_i$, $D K=\sqrt\mu\,w_i$, $E H=0$ and $E K=K$. We have
$$
x=\sqrt A\,H+b,\qquad Db=Eb=0,\qquad Wb=b.
$$
Indeed $\sqrt A\,H=(g-Eg)/(1-\mu)$ and $b$ is orthogonal to the plane. In the ordered basis $(H,K)$ the turn is the positive rotation with cosine $2\mu-1$ and sine $2\sqrt{\mu(1-\mu)}$. Thus
$$
W^{2r}x=b+\sqrt A\big(\cos(r\alpha)H-\sin(r\alpha)K\big),\qquad
a_r=1-A+A\cos(r\alpha).
$$
The complement of the fixed edge has energy $1-a_r^2$. No restriction to a moving active plane was imposed on the input.

## Calibration from two signed reads

Knowing the prescribed initial value $a_0=1$, the first two subsequent values recover
$$
c=\frac{1-a_2}{2(1-a_1)}-1=\cos\alpha,\qquad
A=\frac{1-a_1}{1-c},\qquad
\Delta=\|W^2x-x\|=\sqrt{2(1-a_1)}=4\sqrt{A\mu(1-\mu)}.
$$
Here $0<\mu<1/q\le1/2$, so $0<\alpha<\pi$ and both denominators are positive. Even the ordered arities are identified in exact arithmetic,
$$
\mu=\frac{1-\sqrt{(1+c)/2}}2,\quad
\rho_q=\sqrt{A(1-\mu)},\quad \rho_m=A/\rho_q.
$$
The entire scalar sequence follows from $a_{r+2}=2c a_{r+1}-a_r+2(1-c)(1-A)$. This does not distinguish $W$ from $W^{-1}$. The formula is ill-conditioned at large arities. Since $1-a_1=8A\mu(1-\mu)$, errors $o(\mu)$ in $a_1$ suffice for relative chord accuracy. Errors $o(\mu^2)$ in both readings suffice for relative accuracy in $1-c$. Exact integer reconstruction may require still more precision. The [rational check](clock.py) tests the two reflections, recovered parameters and recurrence with fractions.

## Limiting clock and its cost

Let $q\to\infty$ with arbitrary $m>q$. Then $A\to1$ and $\Delta/\alpha\to1$. For any sequence $r\Delta\to s$ the signed read tends to $\cos s$ and the complementary energy to $\sin^2s$. With $r=\lfloor s/\Delta\rfloor$ the phase error is at most $\alpha+T|\alpha/\Delta-1|$ on $[0,T]$. The clock can thus be parametrized by accumulated chord length, extracted from the change of a single fixed preparation. Choosing that convention, keeping track of the count and executing the same operation are distinct assumptions. A scalar cosine is periodic and cannot by itself order all times.

Let $\Pi_u$ project onto the closed span of all outgoing edges at $u$. In the weak operator topology,
$$
W^{2r}\ \longrightarrow\ L_s=I+(\cos s-1)\Pi_u .
$$
For two fixed outgoing labels $i,j$ eventually admitted, the exact entry is
$$
\langle e_{u,j}, W^{2r} e_{u,i}\rangle
=\delta_{ij}+(\cos(r\alpha)-1)\rho_m(\delta_{ij}-1/q).
$$
Indeed $K$ pairs to zero with every outgoing edge. The overlap of $e_{u,j}$ with $\sqrt A\,H$ is $\langle e_{u,j},D e_{u,i}\rangle/(1-\mu)$, evaluated by [G699, r183RootProjectorEntry](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G699HaarFiniteResponseCommutant.lean). Every fixed edge from another root is asymptotically fixed for *all* powers by [OtherPower.uniform](../reactivation/OtherPowerDraft.lean). Pairing preservation controls the reverse entries as well. Finite edge density and the norm bound one extend these matrix elements to the whole carrier.

The convergence is strong precisely when $\sin s=0$. Otherwise a unit root edge would converge strongly to a vector of smaller norm. Conversely when $L_s$ is isometric, expand the squared norm of the difference and use weak convergence. For any input $z$ the energy lost in passing to the weak limit is $\sin^2(s)\|\Pi_u z\|^2$. On the fixed root edge this energy can reappear. For example $L_{\pi/2}^2x=0$ while $L_\pi x=-x$. Thus the weak family fails the composition law. It describes a visible clock with hidden memory, consistent with the earlier [strong-limit obstruction](../reactivation/POWER.md).
