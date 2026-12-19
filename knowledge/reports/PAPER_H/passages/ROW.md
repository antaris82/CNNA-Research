# A fixed edge under an arbitrarily long sequence of successive views

This analytical estimate concerns one site $u$ on the ordinary real Hilbert realization of the named energy completion. Take finitely many layers $(p,m)$, $q\le p<m$ with $q\ge2$, in increasing order with each next lower arity at least the preceding upper arity. Apply [one turn per selected layer](GRID.md). There is no upper bound on the number of layers. For the input unit $e=e_{u,j}$ with $j<q$ and signed return $r=\langle e,y\rangle$ the exact one-step update is
$$
r'=-r+F_p+4\mu(r-1),\qquad F_p=\frac4p-\frac2{p^2},\qquad
\mu=\frac{m-p}{p(m-1)},\qquad r_{\rm initial}=1.
$$
Here $\mu$ is the [star compression coefficient](../local_global/STAR.md). No moving comparison plane is used.

## Projection proof independent of the radial coordinates

Each preceding turn minus the identity has range in the sector of its upper width at $u$. Both its projections have range there. Thus for the present base projection $D$ the input satisfies $y=e+x$ with $Dx=x$. Write $z=De$ and $\rho_p=1-1/p$. The [root projection](../transport/MIX.md) gives $\|z\|^2=\rho_p^2$ and $z$ is visible. Hence $DEz=\mu z$ by star compression. Also $Ee=0$. Expanding $W=(2D-I)(2E-I)$ gives
$$
\langle e,Wy\rangle=r-2(\rho_p^2+r-1)+4\langle Ez,x\rangle.
$$
Since $\langle Ez,x\rangle=\mu\langle z,x\rangle=\mu(r-1)$ and $2(1-\rho_p^2)=F_p$, this is exactly the claimed update. An independent drop-profile derivation follows. The projection proof additionally permits a [block of repeated turns](REPEATS.md).

## Why old tails can be kept

Write $e_i=e_{u,i}$. As in [the radial calculation](../transport/FINITE.md), $R_i(k)$ is the tail below $u\cdot i$ with drops $k^{-d}$ at every depth $d\ge1$ path admitted by arity $k$, zero otherwise. Then
$$
\langle R_i(k),R_i(l)\rangle=\frac1{\max(k,l)-1}.
$$
Incoming edges are orthogonal to these tails. Before a turn $(p,m)$ use the exact representation
$$
y=\sum_{i<p}(b_i e_i+d_i R_i(p))+B,\quad
B\in\operatorname{span}\{R_i(k)-R_i(p):i<p,\ 2\le k\le p\}.
$$
Initially $b_i=\mathbf1_{i=j}$, $d_i=0$, $B=0$. Each difference in $B$ has zero net source at the child and is conserved thereafter. It belongs to both the base and summed child sectors, so the turn fixes $B$.

Put $H_i=e_i+R_i(p)$ and $K_i=R_i(p)-R_i(m)$. The child sum $E$ kills $e_i$ and sends $R_i(p)$ to $K_i$, since $R_i(m)$ is orthogonal to the balanced sector at its own source. Thus $(I-2E)$ sends the part outside $B$ to
$$
z=\sum_{i<p}\left[b_i e_i+d_i(2R_i(m)-R_i(p))\right].
$$
For each balanced test of the base sector, write $g_i$ for its first row. The total under branch $i$ is $g_i$ at every further depth and $\sum_i g_i=0$. Its pairing with $R_i(k)$ for $k\ge p$ is therefore $g_i/(k-1)$. These identities can first be tested on individual Haar blocks and extended by [block density](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockDensity.lean). Since $\sum L_i H_i$ belongs to the sector for $\sum L_i=0$, the base projection of $z$ is exactly $\sum L_i H_i$ where
$$
L_i=\frac{p-1}p(b_i-\bar b)+\left(\frac1p-2\mu\right)(d_i-\bar d).
$$
Bars denote row means on the $p$ admitted edges. Indeed each $H_i$ pairs to $p g_i/(p-1)$, giving precisely the pairing of $z$.

The original turn equals $(I-2D)(I-2E)$. After it, the two coefficients in the representation with tails $R_i(m)$ are
$$
b'_i=b_i-2L_i,\qquad d'_i=d_i-2L_i.
$$
The remaining terms are $B-\sum_{i<p}(d_i+2L_i)K_i$, again differences of tails with widths at most $m$. Replacing $m$ by any larger next width adds only more such differences and pads the rows with zeros. This proves induction without throwing away energy. In particular $b_i-d_i=\mathbf1_{i=j}$ and $\sum b_i=1$ throughout. Substitution at $i=j$ gives the asserted scalar update.

## Uniform bound in the length

Since every turn is isometric, $|r|\le1$. With $h$ turns, the contribution of the $F_p$ terms to $r_h-(-1)^h$ is a finite alternating sum of decreasing positive numbers and has absolute value at most $F_q$. Also
$$
0\le \mu=\frac{p-1}p\left(\frac1{p-1}-\frac1{m-1}\right).
$$
The nonoverlap of the successive width intervals gives $\sum\mu\le1/(q-1)$. Thus for the complete product $U$ at the site,
$$
|r_h-(-1)^h|\le F_q+\frac8{q-1},\qquad
\|Ue-(-1)^he\|^2\le\frac8q+\frac{16}{q-1}.
$$
The estimate also holds for every prefix. It permits arbitrarily many distinct increasing layers. Repeated turns at the very same layer, overlapping intervals and returns to smaller views do not satisfy this proof's assumptions. In particular the [controlled rotation](../transport/MIX.md) is outside the bound.

[Exact controls](grid.py) use projections in a two-level radial basis with all old tails retained. The control builds the projectors independently of the scalar recurrence.
