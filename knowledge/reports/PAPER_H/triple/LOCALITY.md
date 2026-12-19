# The positive-energy complex structure moves every finite-width sector

Work conditionally with the weighted shift $S$, the skew generator $K=S-S^*$, its modulus $H$, and the polar isometry $J_0$ of [GLOBAL_TIME](GLOBAL_TIME.md). Multiplication by $i$ there is $-J_0$. The diagonal test alone cannot decide the status of the **harmonic sector projection** $P=P_{a,q}$ since this projection mixes edge coordinates. Here $a$ is any fixed vertex and $q\ge2$ is the actual finite arity. In the real edge realization one has
$$
 \|(I-P)J_0P\|_{\rm op}\ \ge \sqrt{\rho_q(1-\rho_q^2)}
 \left(\frac12-\frac2{\sqrt{23}}\right)>0,
 \qquad \rho_q=1-1/q.
$$
Thus the sector itself is not closed under the selected complex scalars. This is an analytical result for the specified group and positive-energy convention.

## A contrast and an excluded child

Let $e_0,e_1$ be the first two edges leaving $a$. Set $g=(e_0-e_1)/\sqrt2$ and let $x$ be its uniform continuation to all later generations inside the width-$q$ sector. Each drop splits equally into the first $q$ outgoing drops at the next vertex. Then $Px=x$ by the [balanced contrast formula](../transport/MIX.md), and $\|x\|^2=1/\rho_q$ by summing generation energies. Write
$$
 c=\frac1q\sum_{k<q}w_k,
 \qquad 0\le c\le\frac{\rho_q}{\sqrt q}\le\frac2{3\sqrt3}.
$$
The first bound uses the cumulative squared weight. The last follows by maximizing $(q-1)q^{-3/2}$ at $q=3$.

For any $j\ge q$ put
$$
 y_j=\frac{f_j(e_0)-f_j(e_1)}{\sqrt2},\qquad
 h=y_j-w_j Sg .
$$
The $y_j$ are orthonormal and orthogonal to the entire sector since the second label is excluded. We have $S^*g=0$ by equality of the first two weights, $S^*y_j=w_jg$ and $S^*h=0$. Also $g\perp h$ by generation and $\|h\|^2=1-w_j^2>0$. For every $n\ge0$,
$$
 \langle S^n g,x\rangle=c^n,\qquad
 \langle S^n h,x\rangle=-w_j c^{n+1}.
$$
Indeed the pairing with $g$ gains the factor $c$ at each generation. The descendants of $y_j$ never meet admitted edges.

## The same polar action on two orthogonal shift spaces

For any unit $u$ killed by $S^*$, the sequence $(S^n u)_{n\ge0}$ is orthonormal. Its closed span reduces $S$ since $S^*$ lowers the sequence and kills its initial vector. The two spaces obtained from $g$ and $h/\|h\|$ are orthogonal. Their orthogonal projections commute with $K$, then with $H$ by polynomial approximation and with $J_0$ by $J_0H=K$ and density of the range of $H$. The isometry between the spaces matching the two ordered bases intertwines $S$ and $S^*$ on them. The same argument therefore identifies their $J_0$ matrices.

Let $v=\sum_{n\ge0}c^n S^n g$. The first projection of $x$ is $v$. Its second projection in the matching normalized basis has the coordinates of $-w_j c v/\|h\|$ in the first. Since $y_j=w_j Sg+h$, this gives
$$
 \langle y_j,J_0x\rangle
 =w_j\langle Sg-cg,J_0v\rangle .
$$

## A strictly positive escaping signal

Now $g=(I-cS)v$, $S^*v=cv$ and hence $Sg-cg=(I-cS)Kv$. We have $\|v\|^2=1/(1-c^2)$ and $\|Kv\|^2=\|(S-cI)v\|^2=(1-c^2)\|v\|^2=1$. Since $0\le H\le2I$ one has $H\ge H^2/2$. Consequently
$$
 \langle Sg-cg,J_0v\rangle
 \ge \langle Hv,v\rangle-c\|Kv\|\|v\|
 \ge \frac12-\frac{c}{\sqrt{1-c^2}}
 \ge \frac12-\frac2{\sqrt{23}}>0 .
$$
Summing the squared readings over $j\ge q$ gives a factor $\sum_{j\ge q}w_j^2=1-\rho_q^2$. Normalizing $x$ proves the bound.

## The gap persists as the view grows

There is a different witness using the edge $e$ entering $a$. This edge is orthogonal to the entire sector. Let $c(e)=\langle S e,J_0e\rangle$ as in the [diagonal calculation](GLOBAL_TIME.md). It satisfies $c(e)\ge (1-w_k^2)/2$ for the label $k$ of $e$ at its predecessor. In particular $c(e)\ge29/72$ since $\sup_k w_k^2=7/36$. The maximum occurs at $k=2$, with $w_k^2<2/(k+1)^2$ for $k\ge3$.

Use the unit input $S e$. Since $J_0$ is skew,
$$
 \|(I-P)J_0P\|_{\rm op}
 \ge |\langle e,J_0 P S e\rangle|
 \ge c(e)-\|(I-P)S e\|.
$$
The remaining error tends to zero uniformly in $a$. Indeed for fixed $m\le q$ each of the first $m$ outgoing edge units has projection error $\sqrt{1-\rho_q^2}$ by the [edge diagonal](CALIBRATION.md). By splitting the weighted sum and using contractivity on the tail,
$$
 \|(I-P) S e\|
 \le \sqrt{m}\sqrt{1-\rho_q^2}+\sqrt{1-\rho_m^2}\qquad(2\le m\le q).
$$
Take $q\to\infty$ at fixed $m$, then $m\to\infty$. Hence
$$
 \liminf_{q\to\infty}\inf_a
 \|(I-P_{a,q})J_0P_{a,q}\|_{\rm op}\ge29/72.
$$
Combined with the first bound for the finitely many remaining widths, this gives a strictly positive lower bound over **all** $a$ and $q\ge2$.

Thus none of these original sector projections is complex-linear in the selected positive-energy representation, and mere width enlargement does not remove the defect in operator norm. Alternative observables, other global couplings or a larger representation require separate tests.

## A fixed preparation, including other branch strengths

This is already visible in a single fixed phase orbit. At a fixed vertex use $x=S e$ independently of $q$. The two unit inputs $x$ and $J_0x$ represent the same complex ray. Their original real readings satisfy
$$
 \|P_{a,q}x\|^2\to1,\qquad
 \|P_{a,q}J_0 x\|^2\le 1-|\langle e,J_0x\rangle|^2=1-c(e)^2.
$$
The second bound holds at every width because $P_{a,q}e=0$. Thus the lower limit of their energy difference is at least $841/5184$. Every read invariant on this orbit incurs limiting worst-case absolute error at least $841/10368$ on the two states, by the triangle inequality. These are lower bounds, not predictions of measured frequencies.

Even replacing the weights by any fixed real unit sequence with $\lambda=\sup_j |w_j|<1$ leaves the last argument intact. The pure shift proof, the formula for $c(e)$ and its lower bound still hold. In the estimate on $S e$ replace $\sqrt{1-\rho_m^2}$ by the actual square-summable tail norm. The resulting lower bound for the energy difference is $(1-\lambda^2)^2/4$. The finite-width contrast bound above uses the original weights. The broader conclusion is conditional on the shift form of the generator, not a theorem about every possible response evolution.
