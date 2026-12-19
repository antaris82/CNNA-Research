# Which actual turns can be exchanged?

[GridCommuteDraft.lean](GridCommuteDraft.lean) works on the named Ω energy completion at any common comparison pin. The index $n$ in the code denotes arity $n+2$. Write $u\preceq v$ when $v$ lies in the full cone of $u$, allowing equality. Write $W_p(u,n,m)$ for the native turn at $u$ with arities $n+2,m+2$, carried to pin $p$ by `OtherRoot.move`.

## Exchange across views

Suppose $v\not\preceq u$ and $r\le t\le n\le m$. Then

$$
W_p(u,n,m)W_p(v,r,t)=W_p(v,r,t)W_p(u,n,m).
$$

This follows from `GridCommute.ordered_parts` and `exchange`. The endpoint `commute` specializes to $m=n+1$, $t=r+1$, $r<n$. In particular the larger view can occur at a strict ancestor and the smaller view at a descendant. This includes the case where the descendant is an immediate child and $t=n$. For incomparable sites `disjoint` permits *all* four indices, without inequalities.

Each turn uses one base projection and a sum of projections rooted at selected children. Consider any one of these anchors $a$ at the first site and $d$ at the second. Its index satisfies $d.b\le a.b$. If the root of $d$ is reachable inside the alphabet of $a$, the $d$ projection is nested inside the $a$ projection. Otherwise a reverse reach would place the root of $a$ below $v$. Since $a$ is rooted at $u$ or one step below it, and $v\not\preceq u$, its root must then equal $v$. Antisymmetry forces the two anchor roots to coincide, contradicting failure of forward reach. Thus neither selected reach holds and the sectors are edge-disjoint by `r251_disjoint_of_no_reach`. For incomparable sites the same argument rules out reach in either direction without comparing indices.

The projections therefore commute pairwise across the two sites. The proof passes this identity through the finite sums and both reflections, then uses rebase covariance. The conclusion holds on every input, including a state produced by arbitrarily many earlier moves.

## What the exchange preserves

Replacing adjacent letters under this criterion preserves the completed two-letter map and hence all later states under a common continuation. It need not preserve an intermediate read. The criterion is sufficient. It gives no converse, no schedule for the remaining comparable pairs, and no authority to count a construction step as a physical tick.
