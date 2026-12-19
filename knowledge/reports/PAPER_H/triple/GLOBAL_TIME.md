# Gluing overlapping rotations on the full real Ω carrier

This is a conditional existence construction. Its input is the countably branching oriented Ω with its ordered admitted labels, the real edge Hilbert realization in [MIX](../transport/MIX.md), and the [common calibration](CALIBRATION.md) for a chosen oriented three-site program. Its output is a **single strongly continuous group**. We state separately which choices produce it. No kernel certificate of this global inference is claimed.

## 1. Why the equal coupling fails

Index each oriented edge by its target vertex. An edge $e$ has immediate descendants $f_j(e)$, one for each label $j\ge0$. Every edge is an immediate descendant of exactly one other edge, since Ω has no initial root. Write $J_{ej}$ for the two-axis skew sending $e$ to $f_j(e)$ and $f_j(e)$ to $-e$. Equal nonzero infinitesimal strengths for all pairs at a vertex would send the incoming edge to a vector with infinitely many equal nonzero coefficients. Such a generator cannot have that edge in its domain. Normalizing the first $N$ coefficients by $1/\sqrt N$ keeps unit length but gives a weakly null outgoing vector with no strong limit.

## 2. A specific summable choice from the already ordered views

Ask that the **squared outgoing generator share** on the first $q$ children equal the visible energy of an admitted root edge, for every $q\ge2$. Also require nonnegative weights and exchange of the two first labels. These requirements identify the strength distribution with a previously derived sequence. This identification is a new postulate. With $\rho_q=1-1/q$ they force
$$
 w_0^2=w_1^2=\tfrac18,\qquad
 w_j^2=\rho_{j+1}^2-\rho_j^2\quad(j\ge2),\qquad
 \sum_{j<q}w_j^2=\rho_q^2 .
$$
Thus the infinite squared sum is one. The two initial labels are indistinguishable by membership in the admitted views. Later labels have a distinct first admission. The rule respects this filtration. It does not assign equal strength to all countably many children. Other prescriptions are possible. Even $w_j^2=1/((j+1)(j+2))$ gives a unit sum with a different cumulative law, and the first two entries can be averaged if exchange there is desired. Neither choice is an identification of all finite uniform sector measures.

Define on edge units
$$
 S e=\sum_j w_j f_j(e),\qquad K=S-S^*,\qquad U(t)=\exp(tK).
$$
Different columns of $S$ have disjoint support and norm one. Thus $S$ is an isometry, $K$ is skew-adjoint of norm at most two, and $U$ is an orthogonal group on the whole carrier. In particular $Ke$ has the displayed outgoing vector and a compensating component on the unique predecessor. If that predecessor reaches $e$ at label $k$, the squared speed is $1+w_k^2$. A common group parameter need not give equal speeds at every edge.

## 3. A single execution implementing this group in the limit

For any finite set $F$ of ordered adjacent pairs let $S_F$ keep just those entries of $S$ and $K_F=S_F-S_F^*=\sum_F w_j J_{ej}$. Since $\|S_F\|\le1$, exhaustion gives $K_F\to K$ strongly. For $S_F$ this follows by the square-summable tail of each column and for $S_F^*$ by the unique parent. Uniform boundedness extends both conclusions by density. The exponential series then gives strong convergence of the groups uniformly on bounded time intervals.

The finite programmed execution can approach this same group without taking a different history for every time point. Here is one explicit diagonal construction. Use a fixed enumeration of the ordered adjacent pairs. At starting width $Q$ take a finite set $F_Q$ of size $N\le Q^{1/4}$, for instance the first $\lfloor Q^{1/4}\rfloor$ entries with both labels below $Q$ retained, so that each fixed pair is eventually included. At every successive width $q\ge Q$ perform one sweep of this list, in any order. For each pair use the [14-letter program](MINIMAL.md) at consecutive widths, with orientation $J_{ej}$. In the two-unit calibration replace $d_q^2$ by $w_j^2 d_q^2$. This uses the same branch weights throughout. The threshold is rational. No square root needs to be computed by the finite comparison.

The local norm estimate is uniform over the chosen labels since the frame entries use only their admission. For $b=w_j d_q$ the first crossing gives a local operator differing from $\exp(bJ_{ej})$ in norm by
$$
 O(b/\sqrt q+b^2+q^{-3}).
$$
Indeed the rounding error is additive $O(q^{-3})$ even for very small $b$. The upper hit at $\lceil b/(\delta_*(1-C/\sqrt q))\rceil$ is within $2d_q/\delta_*$ for all large $q$ by the same increment estimate. The exact constant is only for bounding the search. If the threshold vanishes use zero blocks.

Neighboring rotations need not commute. Comparing the product of exponentials and $\exp(d_q K_{F_Q})$ to their common linear term bounds the difference by $O(N^2 d_q^2)$, from the exponential series with $\sum b\le Nd_q$. Hence for $Q\le M\le L\le RQ$ the actual interval product differs in operator norm from
$$
 \exp\big(\sqrt2\log(L/M)\,K_{F_Q}\big)
$$
by $O_R(N/\sqrt Q+N^2/Q+1/Q)=o(1)$. This uses isometric telescoping across entire sweeps. Partial sweeps at complete local block boundaries cost at most $O(N/Q)$ in operator norm by summing the incremental bounds. The choice of order within the sweeps disappears. Other exhausting lists with $N=o(\sqrt Q)$ have the same limit. Schedule size here is a sufficient bound, not a sharp exponent.

Combining the two estimates proves strong convergence to $U(\sqrt2\log(L/M))$ on the real carrier, uniformly on bounded width ratios. The limit has inverses. The forward execution constructs nonnegative parameter differences. This glues **open** regional actions. Its compression to a region need not be the free dynamics of that region in isolation. For instance $Ke$ has nonzero components in all daughter directions. A single closed pair cannot implement this map. There is no conflict with [pair rigidity](../coupling/CONNECTED.md). The prescribed blocks, the equality of the two energy budgets, the weighting law and the sweep protocol are assumptions. The result is stronger than pointwise synthesis and weaker than intrinsic selection.

## 4. Can the complex structure and the energy be recovered?

Here we use the positive square root of a bounded positive operator on a real Hilbert space. The complex scalar convention matters.

First $S^{*n}$ tends strongly to zero. On each unit edge the norm is bounded by $(\sup_j w_j)^n$, with $\sup_j w_j<1$ by the squared sum and at least two positive entries. Use density and contractivity. If $Kx=0$, then $Sx=S^*x$, hence $x=S^{*2}x$ by applying $S^*$. Iteration gives $x=0$. Both $K$ and $H=(K^*K)^{1/2}$ have zero kernel and dense range.

Define $J_0(Hx)=Kx$. This is an isometry of a dense subspace onto a dense subspace, so it extends uniquely to an orthogonal operator. Since $H$ commutes with $K$ by polynomial approximation of the square root, $J_0$ commutes with $H$ on a dense set and hence everywhere. Then $K^2=-H^2$ gives $J_0^2=-I$ by density. Taking multiplication by $i$ to be $-J_0$ yields
$$
 K=-iH,\qquad U(t)=\exp(-itH),\qquad H\ge0 .
$$
For this fixed real generator and the stated sign convention this compatible complex structure is **unique** among orthogonal complex structures giving a nonnegative complex-linear generator. Indeed any such factorization must have the same modulus $H$, then coincide on its dense range. Reversing the original orientation reverses $J_0$. Positivity here uses the class of compatible complex structures as a selection condition. On the ordinary doubled complexification with independent $i$, conjugation changes $iK$ to $-iK$, so both signs occur. This construction is not yet a comparison to any previously chosen CNNA complex structure.

## 5. Which local readings survive?

In fact **only constants** among bounded real edge-diagonal observables commute with $J_0$. Write $c(e)=\langle S e,J_0 e\rangle$. Then
$$
 \langle f_j(e),J_0 e\rangle=w_j c(e).
$$
Indeed $h=f_j(e)-w_j S e$ lies in the kernel of $S^*$. The closed span of $S^n h$ for $n\ge0$ reduces $S$ and is orthogonal to $e$ by descendant support. Its projection commutes with $K,H$ and then with $J_0$ by density of the range of $H$. This proves the claimed equality. If $p$ is the predecessor at label $k$, skewness gives
$$
 c(e)+w_k^2 c(p)=\langle Ke,J_0 e\rangle
 =\langle e,H e\rangle\ge\tfrac12\|K e\|^2=\tfrac12(1+w_k^2)
$$
since $0\le H\le 2I$. In particular $c(e)\ge(1-w_k^2)/2>0$. Thus every parent-child matrix entry is nonzero. Commutation forces equal diagonal values across every such link and the tree is connected. This excludes every nonempty proper edge subset projection, including any one outgoing row or descendant cone. It leaves open more general observables.

Even the actual **harmonic sector projections** fail to commute, by the separate [excluded-child test](LOCALITY.md). These are not diagonal projections. For any orthogonal projection $P$ that fails the commutation test, no complex-linear self-adjoint observable has expectation $\|Px\|^2$ on all unit inputs. Complex expectations are invariant under $x\mapsto J_0x$, and equality of the two real quadratic forms would imply $P=J_0^*P J_0$ by polarization.

One possible loss of information can be specified exactly. Put $B=J_0^*P J_0$ and $A=(P+B)/2$. This is a complex-linear positive contraction. Its expectation is the mean of the original read over the phase orbit $\cos(\theta)x+\sin(\theta)J_0x$. But
$$
 A-A^2=(P-B)^2/4\ne0 .
$$
Thus the averaged read is an effect that is no longer a projection. Averaging the outcomes of a projection partition gives effects summing strongly to identity. This is a possible replacement for the read. It does not derive averaging, a physical instrument, a collapse, or one outcome per trial.

In fact this replacement is **minimax optimal** for a specified question. Let $r(x)=\|Px\|^2$ on the real unit sphere. Among all real-valued functions $a$ constant on complex phase orbits,
$$
 \inf_a\ \sup_{\|x\|=1}|a(x)-r(x)|=\tfrac12\|P-B\|_{\rm op}.
$$
For each $x$, the inputs $x,J_0x$ must get the same answer, so the worst error is at least half the absolute difference of their readings. The supremum of that difference is the operator norm of the self-adjoint difference $P-B$. The expectation of $A$ attains the bound on taking the supremum since $P-A=(P-B)/2$. No uniqueness among estimators or optimality for a particular ensemble is asserted. For $P_{a,q}$ the [fixed preparation test](LOCALITY.md) gives a positive asymptotic lower bound even for this optimal error.

## 6. The lower edge

There is also no normalized vector at the bottom of the spectrum on this carrier. To see the lower edge, choose a unit $g$ on a sibling contrast orthogonal to the outgoing weight vector. Then $S^*g=0$ and $g,Sg,S^2g,\ldots$ are orthonormal. The unit $x_N=N^{-1/2}\sum_{n<N}S^ng$ has $\|H x_N\|=\|K x_N\|=\sqrt{3/N}$ for $N\ge2$, by cancellation except at three endpoints. Thus the lower edge is zero and injectivity excludes a zero eigenvector. The result does not construct a QFT vacuum, a relativistic spectrum condition, a common local complex observable net, or a classical limit. Those questions require further proofs.

[Finite checks](global_check.py) cover the weights, common generators, order error and low-energy sequence. The limit and polar arguments are analytical.
