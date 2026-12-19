# A reversible memory below the two-star read

**Analytical calculation on the named real energy completion.** A scan can exchange the two strict requests indefinitely while the entire signed outgoing rows at all three sites are identical at scan boundaries. Another protocol permits these requests to direct different finite histories. The resulting feedback is conditional on a controller. Neither the memory nor the choice of a particular controller follows from counting sites alone.

## A fresh branch gives an exact reversal

Take sites $u,v=u\cdot i,w=v\cdot j$ and native turns $A=W(u;p,q)$, $B=W(v;q,m)$, $C=W(w;m,l)$ with $2\le p<q<m<l$, $i<p$, **$p\le j<q$**. Matrix products act right to left. Put $Y=AB$ and let $D,E$ be the base and child projections of $C$. Write $J_P=I-2P$, so the two minus signs cancel in each turn. The cone of $w$ excludes its entering edge.

On that cone the child projection of $B$ acts as $D$. Both the base projection of $B$ and the child projection of $A$ act by the same projection at $v$ on the whole $v$ cone, so the corresponding reflections cancel in $AB$. The base projection of $A$ misses the $w$ cone by the freshness of $j$. These [sector and support facts](../transport/FINITE.md) give the full restriction
$$
Y|_w=J_D,\qquad (YC)|_w=J_E .
$$
The cone is reducing since $Y$ restricts onto it isometrically. As $C=J_D J_E$ is identity outside it,
$$
Y C Y^{-1}=C^{-1},\qquad C Y C=Y .
$$
Consequently moving each $C$ past each $Y$ reverses its exponent. Every word in the two blocks is $C^kY^n$ with signed count $k$ and total number $n$ of $Y$ blocks. For fixed $n$ the entire exterior is independent of $k$. A single $A$ or $B$ need not obey that shielding. This is the read mechanism below. An old label $j<p$ would invalidate the support step.

## A recurring change of the next legal move

Now set $(p,q,m)=(2,3,9)$, $i=0$, $j=2$ and let $l>9$ be any integer. Use the marked upper edge $e$ and its sibling $s$, the three admitted middle edges $f_i$, and $f=f_2$ entering $w$. The radial continuation with total drop one starting at $w$ is $R_k$, with drops $k^{-d}$ at depth $d\ge1$ on admitted branches. Let $G=R_3-R_9$. For $z$ supported on the $w$ cone the two preview functionals are
$$
\langle e,Az\rangle=-\tfrac13\langle R_3,z\rangle,\qquad
\langle f,Bz\rangle=\tfrac89\langle G-R_9,z\rangle .
$$
Indeed in $A^*e$ the initial reflection at $u$ gives drops $-1/4,-1/4,0$ at $v$. The child reflection subtracts twice the ternary sector projection, whose fresh branch is $\tfrac16(f+R_3)$ by the [radial projection formula](../transport/FINITE.md). In $B^*f$ the first reflection contributes $-8R_3/9$ below $w$ and the child reflection adds $16G/9$.

Put $\mu=(l-9)/(9(l-1))$ and $a=(1-\mu)/4$, $b=-(1-\mu)/5$. Use the preparation
$$
r=ae+(a+b)s+b(f_0+f_1+f_2),\qquad x=r+G .
$$
The exterior $r$ is fixed by all three turns. The three equal drops are orthogonal to the middle contrasts. The upper binary contrast pairs to $a-(a+b)+b=0$, and the remaining tests vanish by the same balance or support.

For the overlaps, write $G=H+L$ with $L=\tfrac13\sum_{k<3}(R_{k,3}-R_{k,9})$, where the two-index profiles start **below** the indicated edge at $w$. Thus $L$ belongs to both sector ranges. The remainder $H$ is a visible width-nine contrast, with first values $\mathbf1_{k<3}/3-1/9$ followed by uniform continuation at width nine. The [Gram identity](../transport/FINITE.md) gives
$$
\|G\|^2=3/8,\qquad \|H\|^2=1/4,\qquad \|L\|^2=1/8.
$$
The [visible compression](../local_global/STAR.md) gives $DEH=\mu H$. The vector $R_9$ and $E R_9$ are orthogonal to $G$ by uniformity and zero-sum contrast. In particular $\langle G,J_E G\rangle=(1-4\mu)/8$.

Use the [one-step restart tests](../coupling/COUPLED.md). A current nonzero upper magnitude must fall to at most half under $A$, a current middle magnitude to at most two thirds under $B$. The current reads are $a,b$ on every preparation below.

| State | Next upper | Next middle | Only enabled among these two |
|---|---:|---:|---|
| $x$ | $a-1/8$ | $b+1/3$ | $A$ |
| $YCx$ | $a-(1-4\mu)/24$ | $b+(1-4\mu)/9$ | $B$ |
| $CYx$ | $a-(1-4\mu)/24$ | $b+(1-4\mu)/9$ | $B$ |

The last two preview pairs agree because $CY$ acts by $J_D J_E J_D$ on the cone, and $DG=G$. The inequalities are strict for $0<\mu<1/9$. In particular $(1-4\mu)/9>(1-\mu)/15$, using $\mu<2/17$.

* **Fixed scan.** Repeat $YC$, chronologically $C,B,A$. It acts by $J_E$ on the stored component, so the full state returns after two scans. The outgoing row at $w$ is unchanged because $E$ has only child support. All three current rows and total energy coincide at the two boundaries. The readiness alternates at every scan, although this protocol always executes all three actions.
* **Feedback test.** On an upper request issue $CY^{-1}$, chronologically $A^5,B^5,C$. On a middle request issue $CY$, chronologically $B,A,C$. The inverse is implemented by positive powers at the [two resonances](../selection/PERIOD.md). Both choices agree on $r$ plus the cone because $Y^{\pm1}$ restrict to $J_D$. They act as the involution $J_DJ_EJ_D$ there. Starting at $x$ this generates the alternating histories indefinitely from the same boundary tests without a stored scheduling bit. The two upper rows remain unchanged at the boundaries. The third row can vary. The controller acts on a request by issuing a whole word. It does not check each letter. The choice changes the intermediate history and cost, but **cannot be inferred from the endpoint**. The first cycle uses eleven and three individual turns. This construction presupposes the preparation, tests, blocks and checking times.

## Can one write from an edge alone?

For the following initial histories only, spell words **chronologically**. Prepare $x_0$ from $e$ by ABBBBAAB. The complete rows at $u,v$ are $(29,3)/32$ and $(5,5,-19)/96$, padded by zeros. On the $w$ cone one obtains
$$
x_0|_w=\tfrac{11}{32}G-\tfrac{19}{96}R_9.
$$
These fractions follow by the [two-turn projection matrices](../coupling/COUPLED.md). They are also checked directly in [third.py](third.py). The initial next reads are $229/512,5/24$. For $x_n=C^n x_0$ put
$$
\theta=\arccos(2\mu-1),\qquad d=1-\cos(n\theta),\quad p_n=1-(-1)^n.
$$
The same two current rows remain unchanged. The next reads become
$$
\langle e,A x_n\rangle=229/512+11d/384-19\mu p_n/2304,\qquad
\langle f,B x_n\rangle=5/24-11d/144-19\mu p_n/864 .
$$
Indeed $C$ fixes $L$, rotates $H$ and its partner with cosine $2\mu-1$, and $C^n R_9=R_9-p_n E R_9$ since $DE R_9=0$. The radial identity gives $\|E R_9\|^2=\mu/8$. The two preview formulas above now give the result.

The upper request occurs at $d\le9/44+19\mu p_n/66$. The middle request occurs at $d\ge1-19\mu p_n/66$. These ranges are disjoint. At zero only the upper qualifies. At one only the middle qualifies, for **every** $l>9$. Both and the intervening inactive case recur separately infinitely often under repeated $C$ alone. Indeed $2\cos\theta$ is rational strictly between $-2$ and $-14/9$ and cannot be an integer. A rational multiple of $\pi$ would give an algebraic integer there, so even multiples are dense on the circle. This recurrence probes possible requests while deliberately continuing $C$. It does not execute those requests.

For an additional check with **three** contemporaneous guards take $l=10$ and the edge at $w$ of label 3, the first fresh label beyond width three. Require its nonzero magnitude to drop by a factor at most $8/9$ under $C$. From the distinct preparation ABABBBAB on $e$ the successive enabled sets are $\{C\},\{B\},\{A\},\{B,C\}$. This gives three forced steps followed by an ambiguity using one test per site. The initial word was externally selected.

The [rational controls](third.py) use the orthogonal radial differences and recursively expanded branches of [the finite connected calculation](../coupling/CONNECTED.md). All conclusions above concern fixed upper widths. The oscillating register in this example does not by itself give a common clock through refinement or a single physical outcome.
