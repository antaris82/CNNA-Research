# A seven-letter motif and its minimal sampling block

Use the real Hilbert carrier, three sites, equal-width native involutions $A,B,C$, edge units $e,f$ and signs of [ECHO](ECHO.md). The following result uses a shorter word for a restricted range of widths. The approximations are in operator norm. A separate exact finite search establishes minimality **for two width families and one specified test for the generator**.

## A shorter block

Use rightmost action first. Define
$$
 D=ABCBCAC,\quad L_*=D^2,\quad Y=BCBC,\quad K=ACAC .
$$
Thus the chronological motif is $CACBCBA$. Because conjugation by $C$ inverts both $Y$ and $K$,
$$
 A L_* A=Y K C Y K C=Y K Y^{-1}K^{-1}.
$$
Deleting all occurrences of any one letter makes $L_*$ the identity. Its positive scale is
$$
 \delta_*=16\frac{\rho_q\rho_m}{q\rho_l}(1/m-1/l).
$$
If the ratio $(1/q-1/m)/(1/m-1/l)$ stays bounded, then
$$
 \left\|(L_*-I)/\delta_*-J\right\|_{\rm op}=O(q^{-1/2}),\qquad
 J=f\otimes e-e\otimes f.
$$
The clock and concatenation estimates in [ECHO](ECHO.md) now apply with $L_*,\delta_*$ and a common bound on that ratio. The steps are asymptotic to $16/q^3$ for consecutive widths and $4/q^2$ for doubling widths. On $Q\le q<RQ$, using $q^2$ blocks per consecutive triple or $q$ per doubling triple gives respective angles tending to $16\log R$ and $4\log R$. Those counts are choices. One visit per integer $q$ has vanishing tail angle.

### Geometric proof

Put $r=\rho_q, s=\rho_m, t=\rho_l, d=s-r, h=t-s$. Take the sign-adjusted unit contrasts $a,b$ and use
$$
 x=P_Ba,\quad y=P_C b,\quad z=P_C a,\qquad
 \eta=\langle a,b\rangle=rd/s.
$$
The continuation of $a$ below the third site is $r/q$ times its uniform radial profile of width $q$. The [projection formula](ECHO.md) therefore gives
$$
 \|x\|^2=r^2 d/s,\qquad
 U=\|z\|^2=\frac{r^2(t-r)}{q^2t},\qquad
 V=\|y\|^2=\frac{s^2 h}{t},\qquad
 \xi=\langle y,z\rangle=\frac{r s h}{q t}.
$$
In particular $\delta_*=16\xi$ and $\sqrt{UV}=\xi\sqrt{1+d/h}$. Write $p\wedge w=p\otimes w-w\otimes p$. The two-plane reflection formula for $Y$ applies to $K$ too, since $P_CP_A=z\otimes a$ by the same rank-one continuation argument. Thus
$$
 Y-I=4(y\wedge b)+O(V),\qquad K-I=4(z\wedge a)+O(U).
$$
The additive commutator of the two leading wedges is
$$
 \{y\wedge b,z\wedge a\}=\xi(a\wedge b)+O(\xi q^{-1/2}).
$$
Indeed $\langle b,z\rangle=\langle a,y\rangle=\xi$ multiplies terms of size $O(\sqrt U+\sqrt V)$, and $\eta$ multiplies a term of size $O(\sqrt{UV})$. Products involving the error terms of the reflection formulas are $O(\sqrt{UV}(\sqrt U+\sqrt V))$. The factors $Y^{-1}K^{-1}$ in the group commutator correction are $I+O(q^{-1/2})$. Finally $Aa=-a$ and $Ab=b-2\eta a$, so conjugating by $A$ reverses $a\wedge b$ exactly. Since $a,b$ are within $O(q^{-1/2})$ of $e,f$, this proves the formula including its sign.

### A sharp check for widely separated widths

The bounded-ratio assumption can be relaxed. Put $B_*=\eta\sqrt{d/h}$. For arbitrary increasing integer triples,
$$
 (L_*-I)/\delta_*=J+\frac{\eta}{\xi}(z\wedge y)+O\big((1+B_*)/\sqrt q\big).
$$
Indeed retain the $\eta(z\wedge y)$ term in the additive commutator above. Both $Az-z$ and $Ay-y$ have norms at most $2U$ and $2\xi$ respectively by the same rank-one formulas. Their effect on the wedge is $O(\sqrt{UV}(\sqrt U+\sqrt V))$. This also bounds the costs of reflection errors and of replacing the inverse factors by identity. After division by $\xi$ the bound becomes
$$
 O\big(\sqrt{1+d/h}(\sqrt U+\sqrt V)\big)=O\big((1+B_*)/\sqrt q\big).
$$
For $\sqrt V$ use $\sqrt{d+h}\le1/\sqrt q$. For $\sqrt U$ and $m\le2q$, use $h\ge1/(m(m+1))$ so $d/h=O(q)$ and $\sqrt U=O(q^{-3/2})$. If $m>2q$ then $\eta$ is bounded below by a positive constant times $1/q$, giving the other estimate.

The extra skew block annihilates both fixed edges because $z,y$ are supported strictly below them. Its operator norm is exactly $\eta\sqrt{UV-\xi^2}/\xi=B_*$. Thus convergence in the displayed generator test holds precisely when $B_*\to0$. For a different normalization the same necessity follows on any subsequence with $B_*$ bounded below. If $B_*$ stays bounded, testing on $e$ forces the original scale asymptotically. If $B_*\to\infty$, the response on $e$ divided by the operator norm tends to zero. This last obstruction concerns operator norm and need not obstruct individual fixed probes. For example $m=O(q)$ always passes, while $m=q^2, l=m+1$ fails.

## In what sense is the motif shortest?

Fix either $(q,q+1,q+2)$ or $(q,2q,4q)$, always at the same three sites. The alphabet contains only those three involutions, one per site. The word is independent of $q$. Require the first nonzero change of the complete block to yield the fixed plane generator in operator norm, up to scale and orientation. Explicitly, some $\tau_q>0$ tending to zero must give
$$
 (W_q-I)/\tau_q\longrightarrow J\quad\text{or}\quad -J.
$$

Under this test the shortest block has **14 letters**. The only shortest blocks are the cyclic shifts of $D^2$ and their reversals. Thus the shortest repeated motif sampled after a fixed positive number of complete repetitions has **seven letters**. This last assertion concerns words with fixed letter values within a trial. It does not impose a lower bound for different letters, adaptive stopping, selective probes or methods with a rapidly rotating part that fails this generator test.

### Reproducible finite certificate

Here is the complete reduction behind [minimal.py](minimal.py). Let $\epsilon=1/(2\sqrt q),\ j=3$ in the doubling case and $\epsilon=1/q,\ j=2$ in the consecutive case. Use the ordered basis
$$
 (a,b,u',v',t')=(a,b,x/\epsilon,y/\epsilon,z/\epsilon^j).
$$
Its Gram matrix tends to a positive definite limit. The first two vectors are asymptotically orthonormal, orthogonal in the limit to the last three. The third is asymptotically orthogonal to the last two. Its limiting squared norm and the final two-by-two Gram block are, respectively,
$$
 2,\ \begin{pmatrix}1&4\\4&48\end{pmatrix}
 \quad\text{or}\quad
 1,\ \begin{pmatrix}1&1\\1&2\end{pmatrix}.
$$
All entries follow from the preceding pairings and $P_C x=\eta y$. This invariant span has uniformly bounded coordinate condition numbers for sufficiently large $q$. On the span, the three projections act on coordinate columns $(a_0,b_0,u_0,v_0,t_0)$ by replacing all rows with zero except the following.
$$
\begin{aligned}
 P_A:\quad a_0'&=a_0+\eta b_0+
   \frac{\|x\|^2}{\epsilon}u_0+\frac{\xi}{\epsilon}v_0+
   \frac U{\epsilon^j}t_0,\\
 P_B:\quad b_0'&=b_0+\frac V\epsilon v_0+\frac{\xi}{\epsilon^j}t_0,
 &u_0'&=u_0+\epsilon a_0,\\
 P_C:\quad v_0'&=v_0+\epsilon b_0+\eta u_0,
 &t_0'&=t_0+\epsilon^j a_0 .
\end{aligned}
$$
Off this span the projections have mutually orthogonal ranges by the three rank-one formulas. A word with even letter multiplicities acts there as identity. At degree zero the three reflections flip the first, the second and third, and the fourth and fifth coordinate, respectively. Hence a near-identity word must have all three counts even.

Expand each $I-2P$ from these formulas through degree four. In the doubling case $(r,s,t)=(1-4\epsilon^2,1-2\epsilon^2,1-\epsilon^2)$. In the consecutive case they equal $(1-\epsilon,1/(1+\epsilon),(1+\epsilon)/(1+2\epsilon))$. The resulting truncated coefficients are integers. The script starts at the identity and prepends every possible letter except the current leftmost, since adjacent identical letters cancel. It subtracts the identity and takes the first nonzero coefficient matrix. To pass, this must be a positive-degree nonzero multiple of the skew matrix on the first two coordinates alone. This is necessary by uniform conditioning and the limiting Gram matrix. It suffices since the first two basis vectors converge to the fixed edges in norm and the other directions are asymptotically orthogonal to them.

| Family | Nonempty reduced words through 14 | Zero through degree four | Passing words | Coefficient on $a\mapsto b$ |
|---|---:|---:|---:|---|
| Doubling | 49,149 | 0 | 14 | $\pm64\epsilon^4$ |
| Consecutive | 49,149 | 0 | 14 | $\pm16\epsilon^3$ |

The search checks equality of the passing set with the stated shifts and reversals. The zero column is crucial since a word invisible at all tested orders would require more analysis. If a motif of length below seven were sampled after a fixed number of repetitions, its square would have length below 14 and start at identity at degree zero. A fixed positive power of that square multiplies its leading change by the exponent. Squaring any successful sampled word likewise preserves its leading direction. Hence such a shorter motif cannot work.

These are analytical and exact finite computational results. No Lean certificate of the search is claimed. The criterion asks for transport on a previously distinguished plane. Neither the criterion, the choice of sampling after two repetitions, the orientation nor the decision to repeat is selected by this calculation.
