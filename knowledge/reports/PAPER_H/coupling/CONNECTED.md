# Which motions survive on a fixed connected set of stars?

**Analytical classification.** Fix a nonempty finite connected set $S$ of vertices in the undirected parent tree. Use the same real Hilbert carrier, pin, native turns and minimum width $q\to\infty$ as in [PAIR_LIMIT](PAIR_LIMIT.md). Allow arbitrary finite words at sites in $S$, including returns to smaller widths. No site outside $S$ is used. Write

* $H_S$ for the span of the $|S|-1$ oriented edges with both endpoints in $S$,
* $B_a$ for the closed span of edges leaving $a\in S$ whose target is outside $S$,
* $Z$ for the closed span of edges with source outside $S$.

These mutually orthogonal spaces exhaust the carrier. Each $B_a$ is infinite dimensional, even at a site with many addressed children. The exact limit sets are

| Space | Weak operator limits | Strong operator limits |
|---|---|---|
| $H_S$ | Any real contraction | Any real orthogonal map |
| Each $B_a$ | $b_a I$, $-1\le b_a\le1$ | $b_a I$, $b_a=\pm1$ |
| $Z$ | Identity | Identity |

All blocks can be chosen independently. The internal block is absent for one site. Existence here allows external control. In particular three connected sites suffice for a nontrivial continuous rotation on **fixed** edges, whereas the two-site internal space has only one dimension.

## Necessity

The topmost site is unique. For a fixed edge with unaddressed source, either it is outside the top cone or every site is a strict ancestor of its source or in a disjoint cone. Indeed an omitted vertex between two sites would violate connectedness. The common projection argument of [PAIR_LIMIT](PAIR_LIMIT.md) gives convergence to identity on $Z$. At each $a\in S$ permute the first $q$ child subtrees fixing the labels of all children in $S$. No other child subtree at $a$ contains a site of $S$. These permutations commute with the entire word. They make the diagonal readings equal on the admitted external edges there. For an off-diagonal entry involving such an edge and another edge sourced in $S$, its orbit fixing the other edge has at least $q-|S|-1$ elements for large $q$. The row or column Bessel bound sends the entry to zero. This proves the weak upper bound by density. A strong limit preserves norms and a finite-dimensional isometry onto its image in $H_S$ is orthogonal on $H_S$.

## Realizing every strong limit

The [edge mark in MIX §2](../transport/MIX.md) uses exactly the endpoints of its selected edge as sites. It gives a strong sign reversal of any single internal edge. A turn at $a$ gives the whole outgoing row sign in the strong limit by the [root](../reactivation/ROOT.md) and [other-root](../reactivation/OTHER.md) estimates. Composing with marks for its finitely many internal children isolates the sign on $B_a$.

For two internal edges meeting at a vertex the rotation in [MIX §§3–4](../transport/MIX.md) uses only their endpoints. They are either siblings or an incoming and an outgoing edge. The graph of internal edges joined by such incidences is connected whenever there are at least two internal edges. Quarter rotations and single signs implement swaps along this graph. Hence conjugating an incident rotation by permutations gives a rotation in any coordinate plane. Successively rotating pairs of entries to eliminate subdiagonal entries of an orthogonal matrix leaves a triangular orthogonal matrix, which is diagonal with signs. Reversing the elimination realizes the original matrix. Finite products preserve strong convergence under the common norm bound.

## Realizing every weak limit

**One internal scalar.** For an internal edge $a\to b$, the two-site construction in [PAIR_LIMIT](PAIR_LIMIT.md) with $A=d$, $B=C=1$ attenuates only that edge by any $d\in[-1,1]$ in the weak limit.

**One external row scalar.** Let $J$ be the labels of the addressed children of $a$. Use $W=W_a(q,q+1)$ and replace $V$ of the two-site construction by the product of $W_{a\cdot j}(q+1,q+2)$ for $j\in J$. The factors are on disjoint cones. The same fresh-edge calculation applies simultaneously. The middle $V$ reverses precisely the fresh partners for $j\in J$ up to $O(q^{-1/2})$, and fixes the upper inputs. Use $V^t W^s V W^r$ with even counts as in that calculation and limiting angles $\alpha=\beta=\tfrac12\arccos b_a$, $\gamma=\pi$. Every upper internal edge returns with diagonal $\cos(\alpha-\beta)=1$, while each external edge there has diagonal $\cos(\alpha+\beta)=b_a$. Each addressed child row has diagonal $-\cos\gamma=1$. At any other fixed source all four blocks act as identity to vanishing error by the powers estimate. For $J=\varnothing$ this reduces to even powers of $W$ alone. The necessity proof and unit diagonal readings exclude any further entries.

**Combining weak limits.** Multiplication is not jointly weakly continuous. Instead, for realizations $X_q\to X$ and $Y_q\to Y$ in the weak operator topology enumerate the countable edge units. For each fixed $q$ choose $j(q)\ge q$ so large that all matrix entries of $(Y_{j(q)}-Y)X_q$ between the first $q$ units are smaller than $1/q$ in absolute value. This is possible because $X_q$ is fixed during that choice. Then $Y_{j(q)}X_q\to YX$ weakly by density and the common norm bound. The minimum width condition is preserved. These choices may introduce large width gaps. Finite iteration and the real singular value decomposition now give every internal contraction together with all external scalars.

## What stationarity adds

Assume a single execution with a uniformly bounded number $L$ of distinct widths on the whole interval $[0,T]$, and stationary weak limits of its interval propagators forming a weakly continuous semigroup, as in [BLOCK_LIMIT](BLOCK_LIMIT.md). Then every limiting map is **orthogonal on $H_S$ and identity on all other blocks**. This is a necessary condition on one execution. The constructions above realize individual maps, with no assertion of a common history.

Use all internal edges and one fixed external edge per site as simultaneous probes. Their span $F$ has dimension $n=2|S|-1$. The radial construction of [BLOCK_LIMIT](BLOCK_LIMIT.md) extends recursively. For each site use outgoing edges below the maximal width and the radial vectors at the actual widths on its external branches. Expand an internal radial vector at its addressed child as the average of outgoing edges plus their radial continuations, repeating until the last addressed site. This terminates because $S$ is finite. At each step the same contrast and child projection formulas show invariance, starting at the leaves. An incoming edge is fixed by the turns below it. Within each site's width bands isolate all addressed children and the one external probe there. Across $S$ this uses at most $|S|L+(|S|-1)+|S|$ classes. Averaging over within-class permutations gives one invariant space for all probes and inverse words, of dimension at most $D=|S|(L+2)(L+1)$.

Take any $0<\tau\le T$, put $h=\tau/D$, and let $C$ be the limiting map at $h$ restricted to $F$. The Gram matrix of the inverse images of all probe units at times $ih$, $0\le i\le D$, has rank at most $D$. Its limiting blocks at $i\ge j$ are $C^{i-j}$ by stationarity and the semigroup law. Opposite blocks are transposes. Subtract $C$ times the preceding block row from each block row, working upwards from the last row, then perform the transposed column operations. The limit becomes block diagonal with $I_n$ followed by $D$ copies of $I_n-CC^*$. Rank cannot increase past $D$ in the limit because all larger minors vanish. Thus
$$
n+D\,\mathrm{rank}(I_n-CC^*)\le D,
$$
so $C$ is orthogonal. The map at $\tau$ is its $D$-th power. Continuity from identity fixes all external scalar signs, and the semigroup law extends the conclusion to all times.

## Exact restrictions are stronger than larger-site synthesis

Suppose a common real isometric evolution on the carrier has, for **every** adjacent pair, a compression to the two outgoing rows equal to a strong limit attainable on those two sites alone. That compression preserves the full norm of each input in the two rows. Orthogonal projection therefore discarded nothing. Every such edge is sent to itself up to sign by [PAIR_LIMIT](PAIR_LIMIT.md). Since the pairs cover the rows, continuity from identity or $T_t=T_{t/2}^2$ forces the common evolution to be identity.

Consequently any nontrivial internal rotation on a larger set must fail this exact two-site requirement somewhere. This distinguishes a self-contained two-site execution from an open regional observation of a larger process. The obstruction does not cover weaker readings, growing address sets, complex phases or a moving identification of carriers. It provides no selection of a generator or physical time unit.
