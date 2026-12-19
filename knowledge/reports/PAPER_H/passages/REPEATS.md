# How often must a newly admitted layer act?

This is an analytical extension of [the one-turn calculation](ROW.md) on the common energy carrier. The earlier [successive-arity experiment](../order/CLOCK.md) uses a single child projection, with overlap $(p-1)/p^3$, and counts double steps. Here all $p$ admitted child sectors participate, the successor overlap is $1/p^2$ and the count refers to individual turns. We also allow odd counts. At a given site-layer the turns form one block. The [finite reordering theorem](GRID.md) applies to these powered blocks because commuting letters have commuting powers.

## Exact block update

Keep the notation $D,E,W,e,z=De,\rho_p,\mu$ from ROW and let the present input be $y=e+x$, $Dx=x$, with $r=\langle e,y\rangle$. This persists between successive nonoverlapping layers even when blocks contain many turns. Put
$$
A=\frac{\rho_p^2}{1-\mu},\quad
\epsilon=2\arcsin\sqrt\mu,\quad \phi=\pi-\epsilon,\quad
C_t=\cos(t\phi),\quad
d_t=C_t+2\mu\frac{\sin(t\phi)}{\sin\phi}.
$$
For $t$ turns the new return is exactly
$$
r'=1+A(C_t-1)+d_t(r-1).
$$
Indeed $k=Ez$ satisfies $Dk=\mu z$ and $Ek=k$. The plane of $z,k$ has positive Gram determinant $\rho_p^4\mu(1-\mu)$ for strict width increase. The columns of the restricted turn are $(4\mu-1,-2)$ and $(2\mu,-1)$ in this basis. This is a rotation with cosine $2\mu-1$. The vector $v=(z-k)/(1-\mu)$ has norm squared $A$ and $e-v$ lies in both kernels, so $A\le1$ and the return from $e$ alone is $1+A(C_t-1)$. Also $D(e-v)=0$ implies $\langle e-v,x\rangle=0$. Thus $\langle W^{-t}e,x\rangle$ satisfies the rotation recurrence with trace $4\mu-2$. Its starts are $r-1$ and $(4\mu-1)(r-1)$ by the projection proof. This gives $d_t(r-1)$. Both scalar sequences can be computed rationally without angles.

## A length-independent sufficient condition

Let $s=(-1)^t$. Then
$$
|C_t-s|\le 2t^2\mu,\qquad |d_t-C_t|\le 2t\mu
$$
by $|\sin(nt)|\le n|\sin t|$ for nonnegative integers $n$ and real arguments. Because $A-\rho_p^2=A\mu$ and $|r|\le1$,
$$
|r'-sr-\mathbf1_{t\ \mathrm{odd}} F_p|\le 12t^2\mu.
$$
For $t=0$ this holds directly. For $t\ge1$ the three error bounds are $2\mu$, $2t^2\mu$ and $4(t^2+t)\mu$. Only odd blocks contribute the $F_p$ correction. Their contributions alternate after multiplication by subsequent signs. Consequently
$$
\left|r_{\rm final}-(-1)^{\sum_i t_i}\right|
\le F_q+12\sum_i t_i^2\mu_i.
$$
This suffices for strong approximation by a sign on $e$ whenever the right side vanishes. It covers uniformly bounded repetitions with arbitrary nonoverlapping intervals. For consecutive widths, $t_p=O(p^{1/2-\delta})$ for fixed $\delta>0$ suffices over unrestricted tails. The weaker $t_p=o(\sqrt p)$ suffices on bounded ratios of terminal to starting width. The sum bound alone does not extend that weaker conclusion to unbounded ratios.

## The critical scale and its rate

At successive layers $(p,p+1)$ for $q\le p<M$ assume $t_p=\kappa\sqrt p+O(1)$ with $\kappa\ge0$ fixed. Here $\mu=1/p^2$, $A=(p-1)/(p+1)$, $\epsilon=2/p+O(p^{-3})$. With $s_p=(-1)^{t_p}$ the exact update gives
$$
r'=s_p(1-2\kappa^2/p)r+(1-s_p)2/p+O(p^{-3/2}).
$$
Indeed $C_{t_p}=s_p(1-2\kappa^2/p)+O(p^{-3/2})$ and $d_{t_p}-C_{t_p}=O(p^{-3/2})$. Multiply each update by the cumulative parity $S_{p+1}=\prod_{j=q}^p s_j$, with $S_q=1$. The remaining forcing is $2(S_{p+1}-S_p)/p$. In the final product its weights are
$$
w_p=\frac2p\prod_{k=p+1}^{M-1}(1-2\kappa^2/k).
$$
For large $q$ they are positive, at most $2/q$, and monotone since $w_{p+1}/w_p=p/(p+1-2\kappa^2)$. Summation by parts gives total forcing $O(1/q)$. All other errors add to $O(q^{-1/2})$. Taking logarithms of the positive product gives
$$
S_M r_{\rm final}=(M/q)^{-2\kappa^2}+O(q^{-1/2})
$$
uniformly in $M\ge q$. For $M/q\to L>1$ and $\kappa>0$ the modulus is strictly below one. The [off-diagonal test](DIAGONAL.md) explains why this gives attenuation in weak fixed-edge readings, with no strong contraction limit of the original isometries. The logarithm of the width ratio is an index of this comparison, with no assignment in physical seconds.

## Two stopping tests without fitted repetition counts

Use the same reference edge $e$ to calibrate each new layer. By symmetry of the admitted edges, every choice $j<p$ gives the same calibration. For positive **even** $t$ the displacement of this reference is
$$
L_p(t)=\|W^te-e\|^2=2A(1-\cos(t\epsilon)).
$$
Consider the first such $t$ with $L_p(t)\ge T_p$. Two possible thresholds are already determined by the response.

| Threshold | Native origin | First count | Limiting signed return at width ratio $L$ |
|---|---|---|---|
| $T_p=1-\rho_p^2$ | Energy missed by the base projection of $e$ | $\sqrt{p/2}+O(1)$ | $L^{-1}$ |
| $T_p=4\rho_p^3/p$ | Total energy on the $p-1$ other first-row edges after one turn | $\sqrt p+O(1)$ | $L^{-2}$ |

The second value follows from [the first row](../transport/FINITE.md) since each sibling receives amplitude $2\rho_p/p$. Both thresholds are at most one. Taking the nearest even integer to $\pi/\epsilon$ reaches at least $3A\ge1$ since $\epsilon\le\pi/3$. Thus a finite first count exists. The comparison can use the rational recurrence for $C_t$. For $T_p=c/p+O(p^{-2})$, $c>0$, the first real crossing on the increasing part is $\arccos(1-T_p/(2A))/\epsilon=\sqrt{cp}/2+O(p^{-1/2})$. For sufficiently large $p$ rounding upward to an even integer still lies on that increasing part. The critical law gives both entries of the last column.

The order of growth can therefore follow from balancing actual response quantities. Choosing which quantity to balance is consequential. The even sampling rule is consequential too. At the very first single turn $\|We-e\|^2=4\rho_p^2\ge1$, so allowing every turn with this displacement would trigger immediately. These two examples calibrate with a fixed reference and then execute the resulting schedule on the evolving state. They do not model threshold detection on the current state or derive a self-triggering evolution. Neither threshold is forced by the order of word extension.

[Exact controls](grid.py) compare the powered recurrence with radial Gram projections and check the first even crossings.
