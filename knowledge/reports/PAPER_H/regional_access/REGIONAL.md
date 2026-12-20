# Growing harmonic sectors recover the evolving preparation

**Analytical extension of CL-280.** Use exactly the conditional real edge carrier, ordered weights, pure isometry $S$, $K=S-S^*$, $U(t)=e^{tK}$ and $J_0$ of [GLOBAL_TIME](../triple/GLOBAL_TIME.md). No new dynamics. The actual regional projections are $P_{a,q}$, not coordinate masks. See [MIX](../transport/MIX.md) for the native balanced blocks and [SPECTRAL §2](../phase_reference/SPECTRAL.md) for the opposite, fixed-base sublinear-width obstruction. In this supplement $q$ is actual arity, not its index.

## 1. A uniform comparison with row contrasts

Let $Q_{a,q}$ be the real coordinate projection onto all edges in the selected $q$-ary descendant tree of $a$. Inside that coordinate space let $B_{a,q}$ project onto the orthogonal sum of zero-sum rows: at every selected vertex subtract the mean on the first $q$ outgoing edges. This auxiliary comparison is not a new native operation. A finitely supported row-contrast $z$ placed at one vertex has the exact balanced harmonic continuation $Tz$, given by splitting its drops equally among admitted children on each subsequent generation. Its energy is $\|z\|^2\sum_{k\ge0}q^{-k}=\|z\|^2/\rho_q$. The continued vectors of different rows are orthogonal (at each common descendant row the higher continuation is uniform and the lower contrast sums to zero; subsequently their pairing also vanishes by the same sum). This is also the block orthogonality used in MIX. Their closed span is the entire actual harmonic sector, by block density there.

Each tail $(T-I)z$ is row-uniform, orthogonal to the range of $B$. Therefore $D=\sqrt{\rho_q}T$ extends to an isometry from $\operatorname{ran}B$ onto $\operatorname{ran}P$, and with $\iota$ the inclusion of that row space,
$$
\|(D-\iota)z\|^2=2(1-\sqrt{\rho_q})\|z\|^2,\qquad
\|P-B\|\le 2\sqrt{2(1-\sqrt{\rho_q})}.
$$
Indeed $P=DD^*$, $B=\iota\iota^*$; expand their difference. Unlike an edge-by-edge bound this estimate does not grow with the number of admitted vertices. It does NOT show that $P$ approaches the full coordinate projection in operator norm: row-uniform vectors are a counterexample to that inference.

## 2. Growth estimate in a genuine weighted wandering chain

Take a finitely supported unit row vector $g\in\ker S^*$, on the children of some vertex, and initial vector $S^r g$, $r\ge0$. This is an analytical test vector, not an extra preparation assumption for the final density theorem. Its chain is an invariant reducing subspace. Assume the root row and its finite support lie in the selected tree. Write
$$
U(t)S^r g=\sum_{m\ge0}c_m(t) S^m g,\quad \sum_m |c_m(t)|^2=1.
$$
The vectors have different heights. The exact descendant product gives $\|Q S^m g\|^2=\rho_q^{2m}$. Hence, with $N$ the chain order,
$$
\|(I-Q)U(t)S^r g\|^2=\sum_m |c_m(t)|^2(1-\rho_q^{2m})\le (1-\rho_q^2)(r+2|t|).
$$
For completeness the expectation bound does not require the unbounded commutator of $N$: use the bounded diagonal $N_L=\min(N,L)$, whose adjacent differences are at most one. Since $[N_L,K]$ is the sum of two weighted shifts of norm at most one, the derivative of its expectation has magnitude at most two. The initial expectation is at most $r$. Integrate and then increase $L$ using monotone convergence.

The row-uniform loss also has an explicit estimate. On the initial row, the squared mean component is at most $s/q$ where $s=|\operatorname{supp}g|$. For $m\ge1$ the final row coefficients are proportional to $(w_0,\ldots,w_{q-1})$. Summing squares of the prefixes shows
$$
\|(Q-B)S^m g\|^2=\rho_q^{2(m-1)}\frac{(\sum_{j<q}w_j)^2}{q} .
$$
Here the root row is fully admitted. The weight sum is NOT bounded independently of $q$: for $j\ge2$, $w_j^2\le 2/[j(j+1)]$, so $w_j\le\sqrt2/j$, and $\sum_{j<q}w_j\le2+\sqrt2\log q$. This logarithmic bound suffices. Distinct chain orders again have different heights, so for $x_t=U(t)S^r g$,
$$
\|(I-P)x_t\|\le
\sqrt{(1-\rho_q^2)(r+2|t|)+\frac{s+(2+\sqrt2\log q)^2}{q}}
+2\sqrt{2(1-\sqrt{\rho_q})}.
\tag{1}
$$
The important scaling is $O(\sqrt{(1+|t|)/q}+\log(q)/\sqrt q)$, with constants dependent on the fixed finite test vector. This uses the genuine harmonic projector and not only its coordinate support.

## 3. Density, moving bases, and the actual preparation

Since each outgoing row is orthogonal to other rows and $S^*$ acts on each row by pairing with $w$, $W=\ker S^*$ is the direct sum of the row-wise orthogonal complements of $w$. Finitely supported vectors in each such complement are dense: truncate and correct the lost scalar pairing along one fixed child with nonzero weight. The correction tends to zero by Cauchy--Schwarz. The finite linear span of $S^r g$ for those vectors is therefore dense by purity and Wold decomposition. For any fixed finite sum use (1) on its summands and the triangle inequality. Residual contraction and the isometry of $U(t)$ then give the result for every fixed $x$, including each original edge and $J_0x$.

For one such $x$, given $\varepsilon>0$ choose a finite approximant first, and one ancestor $a$ containing its finitely many root rows and their support. Choose an admission threshold for the finite paths. That one fixed base works to tolerance $\varepsilon$ for the whole orbit if $q$ is sufficiently large relative to $1+|t|$. More explicitly, for any target error the sufficient width can be chosen $q\ge C_{x,\varepsilon}(1+|t|)$, with the constant large enough also to control the logarithmic term and admit the paths. The base and bound depend on the preparation and error; not uniform over all unit states.

For a single limit let $a(t)$ exhaust the ancestors along the common zero spine, moving only backwards with unbounded ancestor depth, and $q(t)/(1+|t|)\to\infty$. Each fixed finite set of root rows and support is eventually admitted: the extra spine labels are zero and the remaining finite path labels are fixed. Then by the preceding density proof
$$
\boxed{\|(I-P_{a(t),q(t)}) U(t)x\|\longrightarrow 0\quad (|t|\to\infty)}
$$
for every fixed $x$. This is strong control along an evolving orbit, not operator-norm control; a state chosen in the complement at each time defeats any uniform bound over all inputs. Keeping the same fixed base forever need not capture all wandering ancestry. The variable-base statement has no such defect. The same choice works for $J_0 x$ because $U$ commutes with $J_0$. Thus the phase-averaged effect also approaches unit energy on every fixed unit orbit, although the operator-norm local complex-linearity obstruction of LOCALITY remains.

Comparison with the established sublinear obstruction: at fixed base $q=o(|t|)$ loses all energy; sufficiently large linear width retains arbitrarily much of a chosen orbit using a suitable base; superlinear width with exhausting ancestry recovers the orbit in the stated strong sense. We have not proved the exact crossover function at $q\asymp |t|$, nor ruled out other moving regions at sublinear width.

The supplied global sweep used $t=\sqrt2\log(L/M)$ on bounded width ratios in its limiting proof. The foregoing theorem is about the resulting group, not a simultaneous limit of the original finite sweep for unbounded ratios. Substituting exponential width growth is sufficient in the group estimate but does not demonstrate a self-driven schedule or physical elapsed time. The distinction between order, calibration, and physical time remains essential.

## 4. What information is captured?

Write $L_d$ for the gap read of [SPECTRAL_CLOCK](../active_reference/SPECTRAL_CLOCK.md). Let $A$ be either real quadratic representative of its real/imaginary part: $A=\tfrac12(L_d+L_d^*)$ or $A=(L_d-L_d^*)/(2i)$, each a real self-adjoint contraction on the original real carrier via the derived complex structure. For any unit state $x_t$ and any orthogonal projection $P$,
$$
|\langle x_t,Ax_t\rangle-\langle Px_t,APx_t\rangle|\le2\|(I-P)x_t\|.
$$
Thus both quadratures are approximated by compressions in the large regions, uniformly in $d\in(0,1]$. Since the full read amplitude is bounded below by $1/144$ for each original edge, control of the two quadratures to arbitrarily small error is available at the **operator-comparison** level. The single scalar $\|Px_t\|^2\to1$ contains no late phase information by itself. A regional implementation of the compression is a separate step, not a consequence of large visible energy. See [PROGRAM](PROGRAM.md).

## 5. A time-independent selection criterion, not yet a dynamical selector

A width prescription written as q(t) needs knowledge of the group parameter. Instead fix an exhaustive sequence P_n of actual sectors with bases running backwards along the zero spine and increasing admitted width; every fixed finite collection of edge rows is eventually admitted. The proof above at t=0 gives strong convergence P_n -> I. Given a normalized *current* state x and 0 < epsilon < 1, consider the first n satisfying

    <x,P_n x> > 1 - epsilon^2.

There is a finite such index by strong convergence, and the subsequent contraction-read error is bounded by 2 epsilon, without being told t. Along any fixed unit orbit of the conditional group the least such index tends to infinity as |t| -> infinity: each finite initial list loses all regional energy by SPECTRAL. This is a scale-drift criterion, not an injective time coordinate nor necessarily a monotone tick count. Strict comparison at a smaller index can become undecidable at equality in a constructive representation; the least-index map can be discontinuous at thresholds. A search for a certified strictly passing test can use dovetailing rather than deciding equality, but its result need not be the least index. Exhaustion, tolerance, ability to query the current state without disturbing it, scheduling evaluations on one preparation, and any latching mechanism are additional requirements. This criterion does not autonomously control the native turns or select a unique event. It does show what a feedback rule would need to approximate, rather than importing a clock value as its input.
