# Two exact frequencies from one fixed edge

This analytical refinement of [the adjacent pair](CHAIN.md) uses the same $x,H,K,c,t,A$ and $U=W_1^2 W_0^2$. No new infinite-dimensional ansatz is required. The four moving directions below arise by applying native projections. The conclusions assume the indicated execution order and do not have a new Lean certificate.

## Exact four-dimensional closure

Let $\rho=\rho_q$, $\mu=\mu_0$, $\nu=\mu_1$. For a star with visible span $V$, its active space is the orthogonal sum $(I-E)V\oplus EV$. Off this space $W^2$ is identity by the crossing-span argument in [CHAIN.md](CHAIN.md). On it the turn acts by the same two-dimensional rotation for each unit visible vector and its partner. The two maps from $V$ to the planes' first and second axes preserve pairings, by compression. In particular orthogonal visible directions give orthogonal planes.

For the two selected stars, $H,K,c,t$ are unit vectors and the only nonzero cross pairing is $\langle K,c\rangle=\rho$. Indeed $E_0 c=c$, $E_0 t=0$ and $H$ lies in the upper child kernel. It remains to check $H\perp t$ and to exclude coupling to any other plane.

Write $w'_j$ for the lower visible modes and $F_k$ for its summand cuts. By [StarCompression.single_rank](../local_global/StarCompressionDraft.lean), $F_k w'_j=g_{kj} F_k w'_k$ with diagonal $g_{kk}=1$ and off-diagonal $-1/(m-1)$. By [CrossCoupling.old_closed and fresh](../local_global/CrossCouplingDraft.lean) and [StarOverlap.cross_old and cross_fresh](../local_global/StarOverlapDraft.lean),
$$
\langle w_i,E_1 w'_j\rangle=
\frac{\rho\nu}{q}\sum_{k<q}g_{kj}
=\nu\langle w_i,w'_j\rangle .
$$
The old-label sum equals $(m-q)/(m-1)$ and the fresh-label sum equals $-q/(m-1)$. Thus $w_i$ is orthogonal to the entire lower hidden partner span $(\nu I-E_1)V_1$. This span is orthogonal to the range of $E_0$ by the lower cut kernel and sibling disjointness. Hence $H$ is fixed by $W_1^2$. The projection of $K$ on the lower active space is precisely $\rho c$.

For any $z$ in the lower active space the projection at $(v,l)$ fixes $z$, since both $(v,m)$ and every $(v\cdot j,l)$ with $j<m$ are nested in it. Applying `single_rank` to the upper star with target arity $l$ shows
$$
\langle w_j,z\rangle=\langle w_j,w_i\rangle\langle w_i,z\rangle
$$
for every upper mode. It follows that $t$ is orthogonal to both upper active summands and $W_0^2t=t$. Since $c\in E_0H_{\rm ambient}$, it is orthogonal to $(I-E_0)V_0$. Its projection onto $E_0V_0$ equals $\rho K$, by the same pairing formula and the isometry of $E_0/\sqrt\mu$ on $V_0$.

Thus the span of $(H,K,c,t)$ is invariant. Each squared turn is its specified rotation on one plane and fixes the orthogonal complement of that plane **within this span**. The determinant of the Gram matrix is $1-\rho^2>0$. The residual $b=x-\sqrt A H$ is orthogonal to the span and fixed by both squared turns, since $x$ and $H$ are fixed by the lower one.

## Exact spectrum and survival amplitude

Write $P=1-\cos\alpha=8\mu(1-\mu)$ and $Q=1-\cos\beta=8\nu(1-\nu)$. Put
$$
B=P+Q-\tfrac12\rho^2 P Q,\qquad C=(1-\rho^2)P Q .
$$
The two angle gaps $s_\pm=1-\cos\theta_\pm$ with $0\le\theta_-\le\theta_+\le\pi$ are the roots of
$$
s^2-Bs+C=0.
$$
Indeed, the product of the two rotations restricted to the four-space has determinant one and trace $4-2P-2Q+\rho^2PQ$. The cross term comes from the sole overlap between their orthonormal frames. For the other invariant, $\det(I-U)=\det(W_1^{-2}-W_0^2)$ on this space. The latter difference is the congruence by the four frame columns of the two blocks $I-R(-\alpha)$ and $R(\beta)-I$. Its determinant is $(1-\rho^2)4PQ$. Real orthogonality gives the conjugate angle pairs and the stated quadratic. At $s=P$ the polynomial equals $-\rho^2 P Q(1-P/2)<0$, proving $0<s_-<P<s_+$. At $s=2$ it equals $(2-P)(2-Q)>0$, so $s_+<2$.

Since $W_1^2H=H$ we have $\langle H,UH\rangle=\cos\alpha$. Resolving the two orthogonal rotation planes therefore gives
$$
a_n=\langle x,U^n x\rangle=1-A+A\left(\eta\cos(n\theta_+)+(1-\eta)\cos(n\theta_-)\right),
\qquad \eta=\frac{P-s_-}{s_+-s_-}.
$$
Both oscillatory weights are strictly positive. In particular, a paired history has a second nonconstant contribution even though the leading three-coordinate limit has a fixed axis.

## Four reads calibrate both frequencies

Let $M_k=A(\eta s_+^k+(1-\eta)s_-^k)$ for $k\ge1$. Expanding the first four cosine multiples gives
$$
a_1=1-M_1,\quad a_2=1-4M_1+2M_2,\quad
a_3=1-9M_1+12M_2-4M_3,\quad
a_4=1-16M_1+40M_2-32M_3+8M_4 .
$$
These are triangular. Solve $M_3=B M_2-C M_1$ and $M_4=B M_3-C M_2$ for the quadratic. The determinant $M_1 M_3-M_2^2=A^2\eta(1-\eta)s_+s_-(s_+-s_-)^2$ is positive. Recover both gaps, then both weights from $M_1,M_2$. This identifies the scalar signal from four consecutive signed values following the known start. It does not determine time orientation and it loses numerical conditioning under refinement.

## A slower time scale

For $m=q+1$, $l=q+2$, $\mu=1/q^2$, $\nu=1/(q+1)^2$. Hence $B\sim16/q^2$, $C\sim128/q^5$, $s_+\sim16/q^2$ and $s_-\sim8/q^3$. Consequently
$$
\theta_+\sim 4\sqrt2/q,\qquad
\theta_-\sim 4/q^{3/2},\qquad \eta\to\tfrac12 .
$$
A single fixed edge thus detects two different scales from the *same* prescribed history. The first is visible at order $q$ cycles. Resolving the slower phase takes order $q^{3/2}$ cycles. Their ratio diverges, so no rescaling keeps both phase speeds finite and nonzero. The full scalar read still contains the fast mode on the slower scale. The result gives no convergence of unfiltered readings on that scale, no rule selecting which history executes and no identification with a spacetime translation.
