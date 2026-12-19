# A strong limit of complete powers even when the generator test fails

Use $L_*=A[Y,K]A$ of [MINIMAL](MINIMAL.md) with its scale $\delta_*=16\xi$. For **all** integer triples $q<m<l$ with $q\to\infty$ we have
$$
 L_*^{\lfloor t/\delta_*\rfloor} \longrightarrow \exp(tJ)
$$
strongly, uniformly on bounded nonnegative time intervals. This is a fixed-width trial repeated for each triple. No bound on the width ratios is needed. The result concerns powers. An unbounded family of difference quotients cannot converge strongly on the entire carrier. In particular this argument does not identify a reference chord with $\delta_*$ for arbitrary gaps. The proof uses real Hilbert space analysis.

## Removing two moving input directions

In the notation of MINIMAL put
$$
 \tau=\|y\|,\quad \nu=\|z\|,\quad p=y/\tau,\quad r'=z/\nu,\quad
 \lambda=\langle p,r'\rangle=\sqrt{h/(d+h)}.
$$
Write $V_1=(b,p)$ and $V_2=(a,r')$ for the column maps from the Euclidean plane. Their Gram matrices equal identity up to $O(q^{-1/2})$, and
$$
 V_1^* V_2 =
 \begin{pmatrix}\eta&\tau\lambda\\\nu\lambda&\lambda\end{pmatrix},
 \qquad \delta_*=16\tau\nu\lambda .
$$
The exact plane supports and wedge expansions in MINIMAL yield
$$
 Y-I=\tau V_1 D V_1^*,\qquad K-I=\nu V_2 H V_2^*,\qquad
 D,H=4\begin{pmatrix}0&-1\\1&0\end{pmatrix}+O(q^{-1/2}).
$$
Indeed apply the bounded left inverses $(V_i^*V_i)^{-1}V_i^*$ and their adjoints to the plane formulas. With $U_0=Y^{-1}K^{-1}A$ and $N=V_1^*V_2$,
$$
 (L_*-I)/\delta_*=
 \frac{A}{16\lambda}\big(V_1 D N H V_2^*-V_2 H N^*D V_1^*\big)U_0 .
$$
Split $N$ into $\eta e_1 e_1^*$ and the remaining three entries. Here $e_1$ is the first coordinate vector of the plane. The second part divided by $\lambda$ differs from $e_2 e_2^*$ by $O(q^{-1/2})$. Its contribution is $J+O(q^{-1/2})$ in operator norm. In fact before conjugation by $A$ the leading term is $a\otimes b-b\otimes a$, and $U_0=A+O(q^{-1/2})$. This estimate is independent of the size of $\eta/\lambda$.

For $\lambda\ge1/2$ the omitted contribution is $O(\eta)$ and we put $P=I$. Otherwise define $P$ to project orthogonally away from the two input directions
$$
 U_0^* V_2 H^* e_1,\qquad U_0^* V_1 D^* e_1 .
$$
The entire $\eta$ contribution then annihilates $P$ **exactly**. These two vectors differ from $-4r'$ and $-4p$ respectively by $O(q^{-1/2})$, since $P_A r'=\nu a$ and $P_A p=\nu\lambda a$. They stay uniformly independent by $\lambda<1/2$. Both normalized contrasts $p,r'$ tend weakly to zero. On each fixed outgoing label at $w$ their absolute amplitudes are eventually $\sqrt{\rho_l h}$ and $\sqrt{\rho_l(d+h)}$ by the radial projection formula. Each has tail norm $1/\sqrt l$ below that row. Thus for every finite edge sum $g$,
$$
 \|(I-P)g\|=O_g(q^{-1/2}),\qquad
 \|(I-P)J\|+\|J(I-P)\|=O(q^{-1/2}).
$$
The latter uses only $e,f$. These estimates hold even for triples where the original difference quotient has unbounded norm.

## Accumulation over many repeats

It follows that $\|(L_*-I)P/\delta_*-PJ\|=O(q^{-1/2})$. Exponentiation of the bounded target generator and telescoping by isometries give
$$
 \|L_*^n P-P\exp(n\delta_*J)\|_{\rm op}\le C n\delta_*/\sqrt q.
$$
For each finite edge sum the two omitted projections cost $O_g(q^{-1/2})$ uniformly in $n$, since the ideal evolution adds only bounded multiples of $e,f$. Rounding and density now prove the claim. The auxiliary projection is used only in the comparison. The actual words act on the original input. Differences of counts prove convergence of all sampled interval propagators on the same bounded interval.

For varying triples, group consecutive identical blocks into runs. Use the same edges and assume minimum width $Q\to\infty$ and a bounded sum of formula times. The comparison on the ideal trajectory gives a total error on a finite edge sum at most
$$
 C_g\left(\frac{\sum_i n_i\delta_{*,i}}{\sqrt Q}+
 \sum_{i:\,\lambda_i<1/2} q_i^{-1/2}\right)
$$
by telescoping over runs $i$ of lengths $n_i$. In particular $o(\sqrt Q)$ such small-overlap runs suffice even if their lengths are unbounded. Runs with $\lambda_i\ge1/2$ require no such count condition. When the [operator-norm criterion](MINIMAL.md) holds uniformly over all blocks, one can instead telescope the original approximations directly without any projection cost. No general conclusion for arbitrary rapid switching among triples failing that criterion follows here.
