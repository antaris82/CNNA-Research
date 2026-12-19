# Can a switch move discrepancy across actual Ω edges?

This is an analytical derivation in the real edge realization of the named completion. The previous native statements listed below supply the inputs. The finite rational replication is a check, not a Lean replay of the new argument.

## A switch with no fitted parameters

Fix $2\le p<q<m$, a node $u$, a label $j<p$ and its child $v=u\cdot j$. Use $e=e_{u,j}$ and $f_i=e_{v,i}$ for the oriented edge units, all at the same pin. Let $W_0$ be the individual star turn based at $u$ with arities $(p,q)$, and $W_1$ the one at $v$ with arities $(q,m)$. Each turn is $(2D-I)(2E-I)$, where $D$ is the sector projection and $E$ the sum of child sector projections. The rightmost reflection acts first. The chronology and preparation are experimental inputs.

For each fixed output $x$, [GlobalConflict.limit](../frustration/GlobalConflictDraft.lean) identifies its oriented edge coordinate with half of the limiting three-against-three discrepancy. That limiting read has its own growing arities. They are separate from the fixed arities of the actual turns below. In particular we are comparing squared **raw edge coordinates**, without identifying a nonorthogonal mode basis with individual edges.

Put $\rho=(p-1)/p$. The child sum annihilates $e$ by [RootLayer.star_root](../reactivation/RootLayerDraft.lean), so $W_0e=e-2D_0e$. By [G699, `r183RootProjectorEntry`](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G699HaarFiniteResponseCommutant.lean) the outgoing amplitudes at $u$ after this turn are
$$
1-2\rho^2\quad\text{on }j,\qquad 2\rho/p\quad\text{on the other admitted labels}.
$$
The remaining energy below the row is $4\rho^2/p$. The loss at the original single edge is $4\rho^2(1-\rho^2)$ including all siblings and descendants.

## Exact reduction on the lower cone

Use the edge drops of [`r248_mode_path`](../../../../PHASE_II/RESEARCH_R248_GENERAL_ARITY/R248_AncestorInput.lean), [`edge_projection`](../local_global/StarOverlapDraft.lean) and [the root profile](../local_global/LIMITS.md). A balanced block splits its incoming drop equally at every subsequent admitted vertex. On the cone starting at $v$, the part of $W_0 e$ is therefore
$$
x=\frac{c}{p}\sum_{i<p}(f_i+R_i(p)),\qquad c=-2\rho^2 .
$$
Here $R_i(k)$ has drops $k^{-d}$ at depth $d\ge1$ **below** $v\cdot i$ on paths using labels less than $k$, zero elsewhere. In particular $f_i$ is excluded. Its squared tail past depth $N$ is $k^{-N}/(k-1)$, so finite truncations define the vector. The Gram entry on a given branch is
$$
\langle R_i(k),R_i(l)\rangle=\sum_{d\ge1}\frac{\min(k,l)^d}{(kl)^d}
=\frac1{\max(k,l)-1}.
$$
Distinct branches are orthogonal. Everything outside the cone at $v$ is fixed by $W_1$, including the entering edge. This follows by the support of both projections.

Write $D=D_1$, $E=E_1$, and define $H_i=f_i+R_i(q)$, $B_i=R_i(p)-R_i(q)$, $K_i=R_i(q)-R_i(m)$. The following restriction to the span of $f_i,R_i(p),R_i(q),R_i(m)$ for $i<q$ is exact.

* $E$ projects onto the span of all $B_i,K_i$. Each of these differences is a balanced flow in the $m$-sector at $v\cdot i$. The residuals $f_i$ and $R_i(m)$ are orthogonal to that sector by support and zero total drop per level.
* $D$ projects onto all $B_i$ together with the contrasts $H_i-H_j$. Each $B_i$ is balanced in the $q$-sector. For any balanced $q$-sector test $g$ with first row $g_i$ and $\sum_i g_i=0$, conservation gives the same row sum $g_i$ at every later depth within branch $i$. Thus $\langle R_i(k),g\rangle=g_i/(k-1)$ for $k=q,m$ and $\langle f_i,g\rangle=g_i$. All pairings with $f_i,R_i(q),R_i(m)$ are represented by contrasts of the $H_i$. In particular $D\sum_i K_i=0$ although $E\sum_i K_i=\sum_i K_i$. The separate $K_i$ need not be annihilated.

To justify the balanced-flow argument, test first against individual Haar blocks. They separate the projected space by [`r249_zero_of_block_orth`](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockDensity.lean). Conversely each of the balanced flows used above is attained in the closed sector. Keep its drops through level $N$, then split equally forever. Subtract the uniform continuation of each incoming drop from the prescribed next row. Each zero-sum difference gives a Haar block, leaving a finite sum of blocks at this stage. The squared energy of the appended tail is the last row's squared norm divided by branching minus one, hence tends to zero together with the discarded tail. This also explains why the finite Gram reduction does not truncate the underlying tree.

## Formula for every lower turn

Let
$$
\mu=\frac{m-q}{q(m-1)},\qquad \Delta_i=\frac{\mathbf 1_{i<p}}p-\frac1q,\qquad
h=\sum_i\Delta_i H_i,\quad k=\sum_i\Delta_i K_i .
$$
The initial $x$ decomposes as
$$
\frac{c}{p}\sum_{i<p}B_i+\frac{c}{q}\sum_i H_i+c h .
$$
The first term stays fixed. The second alternates between itself and itself minus $(2c/q)\sum_i K_i$, because $D$ annihilates both uniform sums, $E H_i=K_i$ and $E K_i=K_i$. Neither change affects the outgoing row. On the last plane $Dh=h$, $Eh=k$, $Ek=k$, $Dk=\mu h$. The last coefficient is the ratio $\langle K_i,H_i\rangle/\|H_i\|^2$. The [native compression](../local_global/StarCompressionDraft.lean) gives the same coefficient for visible contrasts.

Thus $W_1 h=(4\mu-1)h-2k$ and $W_1 k=2\mu h-k$. The determinant on this plane is one and its trace is $4\mu-2$. Since only $h$ has a nonzero first row,
$$
z_i(n)=\langle f_i,W_1^nW_0 e\rangle=c\left(q^{-1}+d_n\Delta_i\right),\qquad
d_0=1,\quad d_1=4\mu-1,\quad d_{n+2}=(4\mu-2)d_{n+1}-d_n .
$$
The outgoing energy is $c^2[1/q+d_n^2(1/p-1/q)]$. The first child turn makes all $q$ drops equal exactly for $\mu=1/4$. The integer equation $(4-q)m=3q$ under $2\le p<q<m$ forces $(p,q,m)=(2,3,9)$. This characterizes a specified equalization test, without explaining why the system would choose that test.

## A row with period three and a deeper reading with period six

For $(2,3,9)$ the three outgoing edges after the first child turn carry equal amplitudes $-1/6$. The fresh edge has squared weight $1/36$. Reversing the order gives zero there, since $W_1 e=e$. The row energy falls from $1/8$ to $1/12$, with the difference $1/24$ going deeper in the same cone. Let $g$ denote the single edge at $v\cdot2$ with outgoing label zero.

| Lower turns | Row at $v$ | Drop on $g$ | Squared distance from $W_0 e$ |
|---:|---|---:|---:|
| 0 | $(-1/4,-1/4,0)$ | 0 | 0 |
| 1 | $(-1/6,-1/6,-1/6)$ | $-1/18$ | $5/16$ |
| 2 | $(-1/12,-1/12,-1/3)$ | $-1/27$ | $3/16$ |
| 3 | $(-1/4,-1/4,0)$ | $2/27$ | $1/8$ |
| 4 | $(-1/6,-1/6,-1/6)$ | $-7/54$ | $3/16$ |
| 5 | $(-1/12,-1/12,-1/3)$ | $1/27$ | $5/16$ |
| 6 | $(-1/4,-1/4,0)$ | 0 | 0 |

Indeed the plane has trace $-1$ and returns after three turns. The uniform term then gives
$$
W_1^3W_0e-W_0e=\frac13\sum_{i<3}K_i,\qquad
\left\|\frac13\sum_{i<3}K_i\right\|^2
=\frac{3}{9}\left(\frac12-\frac18\right)=\frac18 .
$$
The squared contribution on $g$ changes from zero to $4/729$ even though the entire first row returns. This is a reversible site-dependent record of an intermediate change. It supplies neither an exclusive event nor an elapsed physical duration.

## Refinement control

The full cone at $v$ carries only $\|x\|^2=c^2/(p-1)$ for this preparation. Every power of the child turn preserves that quantity, so even maximizing over all lower repetition counts gives a bound tending to zero as $p$ grows. The fresh signal is a finite-view effect in this test. Additional parent revisits, a changing preparation, or rescaled readings require separate analysis.

[checks.py](checks.py) builds both sets of projections by rational Gram orthogonalization of the drop profiles, independently of the recurrence. It compares 63 strict arity triples at seven counts each, checks both uniform sums against $D,E$ and checks the full three-turn difference in the resonant example. The exact geometric tail sums are part of the proof above.
