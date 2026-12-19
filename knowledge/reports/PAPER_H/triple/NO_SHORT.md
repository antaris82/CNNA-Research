# A fixed short positive program fails for three linked successor views

This analytical obstruction uses the same fixed chain $u,v,w$ as [STRICT_CHAIN](STRICT_CHAIN.md). At site $a$ of depth $r=0,1,2$ from $u$, the only available action is its individual positive turn $W_a(p,p+1)$ with $p=q+r$. The arities stay fixed within each trial. Consider **one common execution**, in any order, on the full real carrier. Choose sample times in $[0,T]$, starting with the identity at time zero. Suppose the number of individual turns between successive samples is $o(q)$ uniformly on this interval. At each finite trial use a finite list of samples, with the last attained operator held between samples.

If these sampled operator paths converge strongly, uniformly on $[0,T]$ on each fixed vector, to a strongly continuous path starting at identity, the limit is identity throughout. In fact **each site must have executed only $o(q)$ turns in total**. This includes any fixed positive word repeated at finer and finer time steps. The test allows the schedule to be chosen using one reference preparation, provided the same schedule acts on every input.

## A separate test at each site

Choose two distinct fixed child labels at that site whose branches contain neither of the other sites. For large $q$ they are below $q$. Use their difference of unit edges divided by $\sqrt2$ as fixed probe $g$. Write $Z_s$ for the same difference with the uniform continuations of width $s$ appended to the edges, $Y_s=\rho_s Z_s$, $y_s=Y_s/\sqrt{\rho_s}$, $\rho_s=1-1/s$. By [the radial formula](../transport/FINITE.md),
$$
\langle Y_s,Y_t\rangle=\rho_{\min(s,t)},\quad
\|y_s\|=1,\quad y_q\to g.
$$
Define $d=(Y_{p+1}-Y_p)/\sqrt{\rho_{p+1}-\rho_p}$. This unit is orthogonal to $y_q,y_p$. It tends weakly to zero. Indeed on every fixed edge in the two subtrees the difference of the two consecutive weighted radial coefficients is $O(q^{-2})$ or smaller, while the divisor has order $1/q$. Use finite-edge density.

Every other letter fixes both $y_q$ and $d$. Descendant sites act on disjoint branches. For each ancestor, $Y_q$ is in both admitted sectors by nesting. The difference $Y_{p+1}-Y_p$ pairs to zero with every test of width at most $p$ in the chosen cone. For width $s\le p$, the pairing of $Y_k$ with a balanced test there, $k\ge p$, is the normalized first-row difference of that test, independent of $k$, by conservation of each branch sum. A restriction from an ancestor may also contain an incoming uniform radial part, which pairs to zero by the opposite signs on the two branches. Both ancestor reflections therefore negate $d$ and their product fixes it. These arguments use the [balanced sector decomposition](../coupling/BLOCK_LIMIT.md).

At the selected site $W=W_a(p,p+1)$ restricts to the plane $(y_p,d)$ as
$$
W y_p=-c y_p+s d,\qquad Wd=-s y_p-c d,\qquad
c=1-2/p^2,\quad s=2\sqrt{1-p^{-2}}/p .
$$
Indeed the base cut projects onto $y_p$ there and the child sum onto the direction of $Z_p-Z_{p+1}$, with coordinates proportional to $(1/p,-\sqrt{1-p^{-2}})$. In particular
$$
\|Wy_q+y_q\|\le 2/p+2\|y_q-y_p\|\le8/q
$$
for large $q$, since $p-q\le2$ and $\langle y_q,y_p\rangle=\sqrt{\rho_q/\rho_p}$.

## A forced loss of compactness

Track the input $y_q$, multiplying the running state by $(-1)^k$ after $k$ actions of the selected site. The signed state $x$ obeys $\|x-y_q\|\le8k/q$ by telescoping, however many other letters intervene. Its coefficient $a=\langle d,x\rangle$ is unchanged at all other sites. At the selected site it updates by
$$
a\longmapsto ca-s\langle y_p,x\rangle .
$$
For any fixed $0<\eta<1/100$ and $k\le2\eta q$, the last pairing exceeds $1/2$ for large $q$. Also $s\ge1/q$ and $c^k\ge1/2$. Starting at zero, the coefficient therefore has modulus at least $\eta/4$ whenever $\eta q\le k\le2\eta q$.

If the final count were not $o(q)$, choose such an $\eta$ with total count at least $\eta q$ along a subsequence. The first sampled count reaching $\eta q$ lies in this window by the sample-length bound. The fixed input $g$ gives the same lower bound up to $o(1)$ by isometry. But its purported continuous limiting trajectory has compact image. Pairings of a weakly null unit sequence with a compact set tend uniformly to zero by finite approximation. This contradicts uniform strong convergence. Thus all three total counts are $o(q)$.

## The remaining limit

For any fixed outgoing edge at an addressed site, approximate it by the negative unit evaluation contrast of width $q$ there, as in [MIX](../transport/MIX.md). Every ancestor fixes this proxy. The own turn changes it to its negative up to $O(1/q)$ by the preceding visible-plane estimate. Indeed the width-$q$ and width-$p$ evaluation contrasts on the same label have pairing $\rho_q/\rho_p$ by the radial formula. A direct child turn changes it by $O(1/q)$ as well. The restricted profile is a bounded multiple of the uniform continuation $R(q)$ there. Both projections of that child turn lie in its sector of width $p'+1$ with $p'\le q+2$. The projection of $R(q)$ into this sector has squared norm $1/(q-1)-1/p'=O(q^{-2})$. Any deeper descendant sees a tail of norm $O(q^{-3/2})$. Disjoint cones have no effect.

Telescoping over $o(q)$ letters now gives only the row sign on every such fixed edge up to $o(1)$, uniformly in the samples. Every remaining fixed edge has the common proxy in [CONNECTED](../coupling/CONNECTED.md). Continuity from identity precludes sign changes, and density proves the claim.

The long positive returns in STRICT_CHAIN are outside this bound. The short program with equal widths inside each letter has $s=0$ in the corresponding leakage test. Neither is contradicted. This proof uses unresolved sibling directions. It does not exclude motion on selected inputs alone, weak limits or programs chosen separately for each input.
