# A shared late relative frequency with a vanishing reference

**Scope.** This is an analytical continuation of [GLOBAL_TIME](../triple/GLOBAL_TIME.md) and [LOCALITY](../triple/LOCALITY.md). It uses the actual oriented edge Hilbert carrier, the specified weights, the already conditional global group, and its polar choice of complex scalar. There is no new assumption of a clock variable, exterior reference or detector. Neither the weighting nor the programmed global execution is derived here. The following limits are limits of that completed group, after its construction, and not a uniform-in-unbounded-time estimate on its finite implementing programs.

## 1. Spectrum and loss of all fixed compact readings

Use real scalar product $(\cdot,\cdot)_R$. Define $S e=\sum_j w_j f_j(e)$ on edge units. The squared weights are those of GLOBAL_TIME, with $\sup w_j^2=7/36$, $\sum_{j<q}w_j^2=\rho_q^2$, $\rho_q=1-1/q$. Put $K=S-S^*$, $H=|K|$, $J_0 H=K$, $i=-J_0$. The complex Hilbert scalar product on the same real carrier, linear in the second argument, is
$$
 \langle x,y\rangle=(x,y)_R+i(-J_0x,y)_R.
$$
Write $U(t)=\exp(tK)$.

Let $P_W=I-SS^*$, $W=\ker S^*$. Since $S^{*n}\to0$ strongly, the telescoping projections $S^nP_W S^{*n}$ are orthogonal with strong sum $I$. Thus $S$ acts on the orthogonal sum of $S^nW$ as the unilateral shift. This is obtained directly from the previously proved adjoint decay. On the ordinary complexification of this real decomposition, conjugate by $D e_n=i^n e_n$ in each unilateral chain. Then $D^* K D=-iT$, where $T e_n=e_{n+1}+e_{n-1}$, with $e_{-1}=0$. The sine transform
$$
 e_n\longmapsto\sqrt{2/\pi}\sin((n+1)\theta),\quad 0<\theta<\pi
$$
is unitary by the Fourier sine basis and carries $T$ to multiplication by $2\cos\theta$. Hence $H$ is multiplication by $|2\cos\theta|$ and $J_0$ by $-i\,\operatorname{sign}(2\cos\theta)$ after conjugation. The positive-energy complex space of the real carrier identifies with the positive half of this transform, multiplied by $\sqrt2$ to preserve norms. Indeed its ordinary complexification projection onto the eigenspace $-J_0=iI$ is $(I+iJ_0)/2$; conjugation interchanges the two halves, and restriction to the real carrier followed by the factor $\sqrt2$ preserves its complex scalar product.

The spectrum of $H$ in this representation is all of $[0,2]$, purely absolutely continuous: change variable $E=2\cos\theta$ on $(0,\pi/2)$, where the Lebesgue measure is equivalent to $dE$. In particular there is no nonzero normalizable stationary-energy vector, and no nonzero finite-dimensional invariant subspace of the complex group. The real group also has no nonzero finite-dimensional invariant subspace, by the ordinary complexification and the sine representation.

Moreover $U(t)x\rightharpoonup0$ as $|t|\to\infty$ for **every** fixed $x$. In the sine representation each matrix element integrates an $L^1$ function against $e^{-itE}$ (Cauchy--Schwarz and the monotone change of variable), so the Riemann--Lebesgue lemma applies. For any compact real or complex operator $A$ this gives $\|A U(t)x\|\to0$. Every fixed finite set of edge amplitudes, every fixed finite-rank phase read, and every expectation of a compact observable therefore tends to zero. Norm is preserved, so this is not strong relaxation of the full vector.

## 2. A fixed harmonic sector is infinite rank, but also loses its record

The support of $P_{a,q}$ consists only of edges in the selected $q$-ary descendant tree of $a$ (see [MIX](../transport/MIX.md), §1). Write $Q_{a,q}$ for the coordinate projection onto this edge set; $\|P_{a,q}y\|\le\|Q_{a,q}y\|$. Heights increase by one across an oriented edge, as witnessed by the actual `omegaHeight_step` theorem in [PrimitiveOmegaCore](../../../../GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean). Give each edge the height of its target. For a fixed edge $b$ write $g=P_W b$. It is a vector supported on the single height $h(b)$, since $SS^*b$ is supported on its sibling row. Its cyclic chain $g,Sg,S^2g,\ldots$ is orthogonal and reduces $S$, hence reduces $K$. The images under $Q_{a,q}$ at different chain orders are also orthogonal because they have distinct heights.

For any vector $v$ supported on height $h(b)$, following $n$ edges and landing in the selected descendant tree of $a$ requires that at least the last $(n-L)_+$ labels be below $q$, where one may take $L=|h(b)-h(a)|+1$. The disjoint supports of the descendant columns of $S^n$ and the squared cumulative weights give
$$
 \|Q_{a,q}S^n v\|\le \rho_q^{(n-L)_+}\|v\|.
$$
In fact the total squared weight of all descendant sequences with each of their last $r$ labels admitted is $(\sum_{j<q}w_j^2)^r=\rho_q^{2r}$, and the selected tree condition can only reduce it. Thus the restriction of $Q_{a,q}$ to the cyclic chain of $g$ is compact: projecting first onto the first $N$ normalized chain vectors leaves a tail with operator norm at most $\rho_q^{(N-L)_+}$ by orthogonality. Weak dispersal now proves norm dispersal on that chain.

The real linear span of all $S^r P_W b$, over edge units $b$ and orders $r$, is dense by the telescoping decomposition. The coordinate projection and the group are contractions, so finite approximation gives
$$
 \boxed{\lim_{|t|\to\infty}\|P_{a,q}U(t)x\|=0}
$$
for every fixed finite arity $q$, every fixed $a$, and every fixed $x$. The same result holds for the phase-averaged effect $A=(P_{a,q}+J_0^*P_{a,q}J_0)/2$ at the level of its expectation because $J_0$ commutes with $U$. A projection or effect dominated by a finite sum of these phase-averaged effects cannot have persistent nonzero expectation either.

There is an extension with a growing but fixed-base view. If $q(t)\ge2$ and $q(t)/|t|\to0$, then the same dispersal follows. Here is a bound accounting for the changing projection, for which the preceding compactness argument alone would be insufficient. On the cyclic chain of $g$, the absolute value of the propagator from order $r$ to $n$ is that of
$$
 \frac{2}{\pi}\int_0^\pi \sin((n+1)\theta)\sin((r+1)\theta)e^{-2it\cos\theta}\,d\theta .
$$
For fixed $r$ and $0\le n\le\varepsilon |t|$, $0<\varepsilon\le1/2$, this is $O(|t|^{-1/2})$ uniformly for sufficiently large $|t|$: expand the product into cosines with frequencies $m=n-r,n+r+2$, $|m|\le|t|$. On the intervals adjacent to $0$ and $\pi$ up to $\pi/3$ and from $2\pi/3$, the second derivative of the phase $-2t\cos\theta\pm m\theta$ has magnitude at least $|t|$. The subinterval where the first derivative has magnitude at most $\sqrt{|t|}$ has length at most $2/\sqrt{|t|}$; on each remaining interval integration by parts with monotone first derivative gives $O(|t|^{-1/2})$. On the middle interval the first derivative has magnitude at least $(\sqrt3-1)|t|$ and the same integration by parts after splitting at $\pi/2$ gives $O(|t|^{-1})$. Thus the squared mass in the first $\lfloor\varepsilon |t|\rfloor+1$ chain orders is $O(\varepsilon+|t|^{-1})$. In its complement the coordinate bound is at most
$$
 \rho_{q(t)}^{2(\lfloor\varepsilon |t|\rfloor-L)_+}
 \le \exp[-2(\lfloor\varepsilon |t|\rfloor-L)_+/q(t)] .
$$
By orthogonality of projected orders, this bounds the complementary squared norm. Take the large-time limit at fixed $\varepsilon$, then decrease $\varepsilon$ to zero. Density and contraction extend the result to every $x$. This does not treat widths comparable to or much greater than $|t|$, including the exponential width one could infer from the logarithmic calibration in GLOBAL_TIME. It also does not treat detectors moving in height on a ballistic scale.

## 3. Exact spectral phase at one prepared edge

On the chain decomposition of a unit edge $e$ define $g_n=P_W S^{*n}e$ and $p_n=\|g_n\|^2$. The supports of the $g_n$ are different heights, so they are mutually orthogonal in $W$. Their masses sum to one. In terms of the labels $k_0,k_1,\ldots$ encountered backwards along the ancestors of $e$,
$$
 p_n=a_n(1-w_{k_n}^2),\qquad
 a_0=1,\quad a_n=\prod_{s<n}w_{k_s}^2\le (7/36)^n .
$$
For the actual axis-zero carrier the ancestral sequence is eventually zero, although the estimates work without that property.

For the initial vector $e$ define $A_e(t)=\langle e,U(t)e\rangle$ and $B_e(t)=\langle Se,U(t)e\rangle$ with the complex scalar above. The spectral transform and the orthogonality of the different wandering components give the exact formulae
$$
 A_e(t)=\frac4\pi\sum_{n\ge0}p_n\int_0^{\pi/2}\sin^2((n+1)\theta)e^{-2it\cos\theta}\,d\theta ,
$$
$$
 B_e(t)=\frac{4i}\pi\sum_{n\ge0}p_n\int_0^{\pi/2}\sin((n+1)\theta)\sin((n+2)\theta)e^{-2it\cos\theta}\,d\theta .
$$
The factor $i$ follows because $D^* e_{n+1}=(-i)^{n+1}e_{n+1}$ and the first argument of the scalar product is conjugate linear. These integrals reproduce the earlier polar entry $c(e)=(Se,J_0 e)_R$:
$$
 B_e(0)=ic(e),\qquad
 c(e)=\sum_n p_n c_n,\qquad
 c_n=\frac2\pi\left(1+\frac{(-1)^n}{2n+3}\right).
$$
Indeed the product-of-sines formula integrates directly. Since $8/(5\pi)\le c_n\le 8/(3\pi)$ and $p_0\ge29/36$, with $c_0=8/(3\pi)$, this confirms
$$
 \frac{332}{135\pi}\le c(e)\le\frac8{3\pi}.
$$
In particular [LOCALITY](../triple/LOCALITY.md)'s fixed-preparation asymptotic squared-energy difference has improved lower bound $(332/(135\pi))^2\approx0.612786$. Its assumptions and two-state meaning remain unchanged.

Every child of $e$ has $f_j(e)-w_j Se\in W$. Its forward shift span is reducing and orthogonal to $e$ by descendant height, hence also to $U(t)e$ and $J_0U(t)e$. Consequently
$$
 z_j(t):=\langle f_j(e),U(t)e\rangle=w_j B_e(t),\qquad z_e(t):=A_e(t).
$$
All positive-weight children thus have exactly equal relative phase to the parent wherever the two amplitudes are nonzero. This is for the single-edge initial preparation, not arbitrary superpositions or independently prepared regional inputs.

At time zero $A_e(0)=1$, $A_e'(0)=-ih(e)$ for $h(e)=(e,He)_R$, and $B_e'(0)=1$: its real part is $(Se,Ke)_R=1$ and its imaginary part vanishes since $He$ occupies the even height-parity class of $e$, whereas $Se$ has opposite parity. Writing $p$ for the predecessor reached at label $k$, the identity from GLOBAL_TIME is $h(e)=c(e)+w_k^2c(p)\le\|Ke\|\le\sqrt{43}/6$. The initial relative phase derivative is therefore
$$
 \varphi'_{ej}(0)=h(e)-1/c(e)\le\sqrt{43}/6-3\pi/8< -0.08519.
$$
It is locally a monotone clock reading conditional on the given generator and the initial edge. This initial rate cannot be the same at all edges. For the children of one fixed predecessor $p$, let $a=w_j^2$, $d=c_0-\sum_n p_n(p)c_{n+1}>0$. Then $c(f_j(p))=c_0-ad$ from decomposition of the backwards labels, and the positive lag rate is
$$
 \nu(a)=1/(c_0-ad)-c_0-a(c(p)-d).
$$
Its second derivative is strictly positive, $2d^2/(c_0-ad)^3$, so it cannot take the same value at three or more distinct weights. The given weight sequence has infinitely many distinct squared weights. This excludes a single common initial rate even using the same single-edge preparation rule at every node.

## 4. A common late frequency, without a surviving signal

Use $E=2\cos\theta$. Let $U_n$ denote the Chebyshev polynomial of the second kind, $\sin((n+1)\theta)=\sin\theta\,U_n(\cos\theta)$. The real spectral densities for $A_e$ and $B_e/i$ on $[0,2]$ are
$$
 F_A(E)=\frac{\sqrt{4-E^2}}\pi\sum_n p_n U_n(E/2)^2,\qquad
 F_B(E)=\frac{\sqrt{4-E^2}}\pi\sum_n p_n U_n(E/2)U_{n+1}(E/2).
$$
The sums are smooth with uniform bounds on every fixed derivative order. For example, take any generating-function radius $r$ with $\sqrt{7/36}<r<1$ in $\sum_n U_n(z)u^n=(1-2zu+u^2)^{-1}$. On $|u|=r$, $z\in[-1,1]$, the denominator is bounded away from zero, hence also on a small complex neighborhood. The Cauchy coefficient estimate bounds $U_n$ and each fixed derivative on the interval by a constant times $r^{-n}$. The geometric bound on $p_n$ gives the asserted uniform derivative bounds. This also justifies termwise integration and endpoint expansions.

At the lower endpoint $F_A(0)=a_e=(2/\pi)\sum_{n\text{ even}}p_n>0$, $F_B(0)=0$. At the upper endpoint,
$$
 F_B(E)=\frac2\pi\left(\sum_n p_n(n+1)(n+2)\right)\sqrt{2-E}
       +O((2-E)^{3/2}).
$$
The same square-root expansion holds for $F_A$ with $(n+1)^2$. In particular for $t\to+\infty$ the endpoint asymptotics are
$$
 \boxed{A_e(t)=-i a_e\,t^{-1}+O(t^{-3/2})},\qquad
 \boxed{B_e(t)=i\beta_e e^{i3\pi/4} e^{-2it}t^{-3/2}+O(t^{-2})},
$$
where $\beta_e=\pi^{-1/2}\sum_n p_n(n+1)(n+2)>0$.

For completeness the expansion follows by splitting the smooth lower endpoint contribution and the square-root upper endpoint with a smooth cutoff. At zero integration by parts twice gives $-iF(0)/t+O(t^{-2})$. At two, put $v=2-E$ and replace a cutoff times the leading coefficient $\sqrt v$ by the same coefficient times $\sqrt v e^{-v}$. The difference has integrable second derivative and vanishes together with its first derivative at zero, so its Fourier integral is $O(t^{-2})$. The reference integral is $\Gamma(3/2)(1-it)^{-3/2}$, with leading term $\sqrt\pi e^{3\pi i/4}t^{-3/2}/2$. The derivative bounds above make all constants uniform over the chosen initial edges. Also $a_e\ge2p_0/\pi$, $\beta_e\ge2p_0/\sqrt\pi$, both uniformly positive.

For every fixed edge and every positive-weight child, for sufficiently late times the amplitudes are nonzero and the **relative phase itself** satisfies
$$
 \frac{z_j(t)}{z_e(t)}
 =w_j\frac{\beta_e}{a_e}\,t^{-1/2}\,e^{-i(2t+\pi/4)}\bigl(1+O(t^{-1/2})\bigr).
$$
Thus the relative phase tends to a common late oscillator law, modulo full turns, with angular frequency $-2$ in the given time unit. Its unwrapped derivative satisfies $\varphi_{ej}'(t)=-2+O(t^{-1/2})$. Indeed $A_e'=O(t^{-3/2})$ follows by multiplying $F_A$ by $-iE$, and $B_e'+2iB_e=O(t^{-2})$ by multiplying $F_B$ by $i(2-E)$ inside its defining integral. Dividing by the nonzero amplitudes yields the derivative formula. The common late phase law and derivative estimate apply uniformly across edges (and independent of the positive child weight for the phase). The band edge $2$, and hence the frequency, came from the normalized shift generator. Rescaling that generator rescaled the answer.

But the magnitude of the relational signal itself vanishes:
$$
 |\overline{z_e(t)}z_j(t)|
 = w_j a_e\beta_e\,t^{-5/2}\bigl(1+O(t^{-1/2})\bigr).
$$
This is synchronization of the limiting phase of a diminishing correlation, not uniform stability of a physical reference. There is even an exact perturbation test. Put $x_t=U(t)e$, $v=Se-e\langle e,Se\rangle$. Then $v\perp e$, $\|v\|^2=1-c(e)^2>0$. Perturb $x_t$ by $-2 B_e(t)v/(1-c(e)^2)$ and normalize by its positive norm. The parent amplitude is unchanged before normalization, and the outgoing amplitude is negated. Every daughter's amplitude is negated too, because the perturbation lies in the complex span of $e,Se$ orthogonal to the reducing child residuals. The two normalized vectors differ by $O(t^{-3/2})$ uniformly in anchor, yet the relative phase differs by $\pi$. Alternatively projecting $x_t$ off $e$ makes the parent amplitude exactly zero at cost $O(t^{-1})$. Therefore no fixed precision of state discrimination makes these late local phase reads reliable for nearby states. The math does not supply an autonomous unwrapping record.

Numerical controls in [shift_phase_check.py](shift_phase_check.py) check finite truncations of these integrals, initial rates and late asymptotics for actual eventually-axis-zero ancestry patterns. They are numerical exercises, separate from the analytical estimates.

## 5. Consequences and limits

The model gives both a local initial monotone reading and a common late relative angular frequency on single-edge preparations. The initial local rates differ. The late law is already relative to the stipulated global group parameter, carries a vanishing signal, and has arbitrarily small phase-changing perturbations. At any fixed regional finitary view the group also loses the entire harmonic sector's energy, even though its rank is infinite. This rules out keeping a protected nonzero record there for arbitrarily late times in this model, and even in sublinearly growing views at a fixed base. It does not derive or rule out a single exclusive event, does not exclude transient records, moving or sufficiently rapidly growing regions, or an inequivalent response-controlled generator with protected invariant subspaces. No continuum theorem about all possible Ω evolutions or Lorentzian time is implied. A physically useful intrinsically maintained clock would have to provide a nonvanishing stable phase signal and a dynamically sustained reference, or specify an observable reconstruction of time and error control in a joint limit where the current dispersal/perturbation tests no longer apply.
