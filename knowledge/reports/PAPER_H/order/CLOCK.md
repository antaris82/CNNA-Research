# Successive arities at one edge

Analytical deductions at `2361ca5bdaed15169aca0bb09370219620d48826`. Fix an actual node $u$ and one admitted label $c$. Keep the child $v=u\cdot c$ throughout. Compare the **same ordered double steps**, one at each arity, under two existing ways of following the data. Reading and rewriting the chart gives a limiting phase. Retaining the actual vector gives a uniformly trivial tail. In a third experiment a changed repetition count gives an irreversible limit on fixed observables. This isolates what must be selected by the construction.

## 1. What the order fixes

Write $P_p$ for the sector projection at $u$ of arity $p$ and $D_p$ for that at $v$ of arity $p$. Here $p$ denotes the actual branching degree, with internal index $p-2$. In the complex edge representation of CL-23 put

$$
\lambda_p=(p-1)/p^3,\quad h_p=\sqrt{\lambda_p(1-\lambda_p)},\quad
w_p=\eta_p([c]),\quad y_p=[P_p,D_{p+1}]w_p/h_p .
$$

These are orthonormal chart vectors with $P_pw_p=w_p$, $P_pD_{p+1}w_p=\lambda_p w_p$. The ordered pair and positive normalization fix the rotation $J_pw_p=y_p$, $J_py_p=-w_p$. The direction from $u$ towards $v$ is detectable by same-arity absorption independently of the pin. At the **same** arity $D_p\le P_p$, hence their commutator vanishes. It is the crossing with the enlarged child arity that activates this clock. In particular $P_p,D_{p+1}$ themselves are incomparable in projection order.

Let $R_B=2B-I$. On the active chart $xw_p+by_p\leftrightarrow x+ib$ the word $U_p=(R_{P_p}R_{D_{p+1}})^2$ acts by $e^{-i\theta_p}$ where $\theta_p=4\arcsin\sqrt{\lambda_p}$, and the chord length is $d_p=4h_p$. On the orthogonal complement $U_p=I$. Indeed the two projections reduce the plane by their defining equations, and their commutator has range in this plane by the native global two-mode theorem. Hence the restricted projections on the complement commute.

Order in algebraic notation and chronological order need care. Here the child reflection acts first. The chronological list in `p3psWord` is reversed for expression evaluation. If a construction requires parent first with the same $J_p$, its double step is $U_p^{-1}$. A direction recovered from absorption and a rule for applying the two reflections are distinct assertions. The sign of this plane complex structure makes no assertion about equality to other operators called $J$.

## 2. Carrying the chart through every successor

The existing transport $T_{pq}$ reads $(x,b)$ and writes the same coordinates on the next chart. It is an isometry between the two planes, composes, preserves $J$ there, and equals zero on the source plane's orthogonal complement. Thus a preparation with fixed coordinates and any matrix with fixed chart entries are compatible under this transport. These maps identify states selectively. They do not act unitarily on the whole carrier.

From $p=N$ through $p=M$ apply one $U_p$ and then $T_{p,p+1}$, with no stages skipped. Return the final coordinates to the initial chart. The multiplier is exactly $\exp(-i\sum_{p=N}^{M}\theta_p)$. Uniformly for $M\ge N$,

$$
\sum_{p=N}^{M} d_p =4\log\frac{M+1}{N}+O(N^{-1}),\qquad
0\le \sum_{p=N}^{M}(\theta_p-d_p)=O(N^{-2}).
$$

Indeed $d_p=4/p+O(p^{-2})$, and $\arcsin x-x\sqrt{1-x^2}=O(x^3)$ with nonnegative difference for $x\ge0$ near zero. Compare $1/p$ with $\log(1+1/p)$ and sum the remainders. Using the last cumulative chord sum below $t\ge0$ (including the empty sum), the phase error is at most $O(1/N)$ uniformly in $t$, since the largest remaining chord is $O(1/N)$. This produces a common rotation in intrinsic chord units on finitely many channels following this same arity schedule, including any fixed starting offsets by the harmonic sum estimate. It is independent of which fixed labels are used.

On the transported complex line with this phase convention the generator in Schrödinger notation is $+1$. Its scalar phase gives the identity by conjugation on the complex line's endomorphisms. A real chart read can detect the rotation. On complexifying the **real** plane one obtains both signs. A physical implementation needs a choice of state space and phase reference. This calculation alone gives neither spatial translations nor a positive-energy relativistic theory.

### Why the chart transport belongs to the represented response algebra

Here the same root and label are retained, $q\ge p$. The positive overlap $a_{qp}=\langle w_q,w_p\rangle$ is explicitly
$$
a_{qp}=\frac{(p-1)q}{p(q-1)} .
$$
For an independent check, let $A_p(j)$ equal $1$ at $j=c$ and $-1/(p-1)$ on the remaining admitted labels. The potentials on paths of length $s+1$ beginning with $j$ are $A_p(j)(1-p^{-(s+1)})$ by the root and path formulas. The edge drop at that depth is $-(1-1/p)A_p(j)p^{-s}$, including the first edge at $s=0$. On a common edge $j$ there are $p^s$ continuations of length $s$ of that first label, and the old vector has zero drop off the smaller sector. Summing in the edge realization gives
$$
(1-1/p)(1-1/q)\left(1+\frac{1}{q-1}\right)
\sum_{s\ge0}q^{-s}=a_{qp}.
$$
The first factor in parentheses after the rates sums the products of the amplitudes over all $p$ common first labels.

Extend $J_p=[P_p,D_{p+1}]/h_p$ by its actual commutator action, zero on the perpendicular space. The native two-mode formula and its square give
$$
B_p=-P_p J_p^2P_p=|w_p\rangle\langle w_p|,\qquad
T_{pq}=\frac{B_q B_p-J_q B_q B_p J_p}{a_{qp}} .
$$
Indeed $B_qB_p=a_{qp}|w_q\rangle\langle w_p|$. Using $J_p^*=-J_p$ on the right, the subtracted term supplies the second dyad $a_{qp}|y_q\rangle\langle y_p|$ with positive sign after subtraction. Thus the formula agrees on the **whole carrier** with reading the two old coordinates and rewriting them at $q$. All coefficients use positive real normalizers already available for the adjacent modes and the indicated rational inverse overlap. G685 lines 11–23 allow sectors, products, scalings and sums. This gives a finite expression in the represented real R181 algebra under the edge comparison, with no passage to its norm closure. It does not show that refinement itself applies that expression. The map has a nonzero kernel and cannot equal a product of reversible reflections on the whole carrier. The [extension argument](TRANSPORT.md) gives an orthogonal R181 implementation of its restriction to the active plane.

The base read is transported exactly on the plane by `PHASE_III/Phase3_0200/FoilRegionalNative.lean`, lines 12–35. The crossed child projection is not transported exactly between different arities, since its expectation at the transported $w$ changes from $\lambda_p$ to $\lambda_q$ and $(p-1)/p^3$ strictly decreases for integers $p\ge2$. The full-carrier formula above is an analytical deduction using `PHASE_III/Phase3_0201/FoilO4GlobalClock.lean`, lines 96–110 and 212–217, together with the edge and amplitude sources below.

## 3. What stays on the common carrier

Write $\delta_{a,j}$ for the unit edge with positive drop from parent to child and set $e=-\delta_{u,c}$, $f_p=-\delta_{v,p}$. The R249 amplitude at the selected label is one. The new native draft `EdgeOrderDraft.lean` checks the two drops before normalization in `fixed_drop`, `fresh_zero`, `fresh_projected` and `fresh_commutator`. The pinned root and child potentials of $w_p$ are $0$ and $1-1/p$. Consequently

$$
\langle w_p,e\rangle=1-1/p,\qquad \|w_p-e\|^2=2/p.
$$

But $y_p\in\operatorname{ran}(P_{p+1}-P_p)$ since $D_{p+1}\le P_{p+1}$ and $P_p y_p=0$. Hence the $y_p$ form an orthonormal sequence, orthogonal also to all earlier active planes. The new-edge coefficient of $D_{p+1}w_p$ equals $(p-1)/(p(p+1))$ by the extra-edge formula, and that of $w_p$ vanishes there. Thus

$$
\langle y_p,f_p\rangle=\frac{p-1}{p(p+1)h_p}\to1.
$$

In the **ambient** comparison a chart preparation $xw_p+by_p$ with fixed coordinates has a strong limit precisely for $b=0$. Its weak limit is $xe$. A fixed-entry two-by-two matrix extended by zero converges weakly to its first diagonal entry times $\Pi=|e\rangle\langle e|$. Strong convergence requires its lower-left entry to vanish, since applying to $e$ detects that column. Convergence together with the adjoint requires both off-diagonal entries to vanish. Norm convergence requires also that the second diagonal entry vanish, as seen on $y_p$. In particular the normalized commutator tends weakly to zero while its square tends strongly to $-\Pi$. Multiplication does not pass to this weak limit.

**Uniform escape.** Let $Y_N$ be the projection onto the closed span of $y_p$ for $p\ge N$. For every fixed $A$ in the CL-23 sector algebra, with exterior character $\chi=gEscape$,

$$
\|(A-\chi(A)I)Y_N\|\to0.
$$

Here is a bound accounting even for coherent combinations of the new modes. For a fixed sector generator enclose its anchor and a sector rooted at $v$ under one fixed upper anchor of arity $q$ by directedness. Projection ranges have zero coordinates off their selected edges. For $p>q$ the part of $D_{p+1}w_p$ in this upper edge set is supported below $v$ on paths admitting only labels below $q$. On an edge whose parent lies $s$ steps below $v$, the pure-edge formula gives the difference of the following potentials at $s$ and $s+1$,

$$
b_s=p^{-1}(1-p^{-s})+(p-1)p^{-2}(p+1)^{-s}.
$$

At $s=0$ the difference is $-(p-1)/(p^2(p+1))$. At $s\ge1$ it is bounded in modulus by $2p^{-1-s}$. With at most $q^{s+1}$ such edges per depth, the restricted vector has norm $O_q(p^{-2})$. From $h_p y_p=\lambda_p w_p-D_{p+1}w_p$ the fixed projection of $y_p$ has norm $O_q(1/p)$. Cauchy–Schwarz and $\sum_{p\ge N}p^{-2}=O(1/N)$ prove the assertion for each generator. Apply it to the rightmost factor of each nonconstant monomial, then use norm density. The estimate applies to adjoints as well.

## 4. A single refined clock and apparent mixing

For $|x|^2+|b|^2=1$ the preparations $xw_p+by_p$ therefore tend as states on the fixed algebra to

$$
|x|^2\omega_e+|b|^2\chi .
$$

The relative phase remains available to moving chart reads. For one arity $p$ repeated $\lfloor t/d_p\rfloor$ times, the unitaries converge weakly to $C_t=I+(\cos t-1)\Pi$ for fixed $t\ge0$, with strong convergence failing when $\sin t\ne0$. Indeed the image of a fixed vector equals $C_t$ applied to it plus $-\sin t$ times its $e$ coefficient along $y_p$, up to a norm-null remainder. Conjugation of a fixed observable by these unitaries (adjoint on the left) therefore converges weakly to

$$
A\longmapsto C_t A C_t+\sin^2t\,\chi(A)\Pi.
$$

This unital completely positive family is not a semigroup. Starting in $e$, at $\pi/2$ one reads $\chi$, and at $\pi$ one recovers $\omega_e$. Applying the reduced half-step twice would leave $\chi$ fixed, since $\chi(\Pi)=0$ by the compact inclusion. Apparent disappearance on all fixed probes is compatible with complete return.

## 5. Applying every refinement to the actual vector

Now omit $T_{p,p+1}$. Write $L_{N,M}=U_M^{m_M}\cdots U_N^{m_N}$, $\phi_p=m_p\theta_p$, $a_p=1-\cos\phi_p$, $s_p=\sin\phi_p$ and $S=\sum_{p=N}^M a_p$. For a unit input $z$, let $z_p$ denote the vector immediately before step $p$. Set $r_p=\langle w_p,z_p\rangle$, $b_p'=\langle y_p,z\rangle$, using the inner product linear in its second entry. The $y_p$ coefficient of $z_p$ is exactly $b_p'$ by the earlier-plane orthogonality. Hence

$$
z_{p+1}-z_p=(-a_p r_p+s_p b_p')w_p+(-s_p r_p-a_p b_p')y_p.
$$

The norm of the summed $w_p$ terms is at most $S+\sqrt{2S}$ by $\sum |b_p'|^2\le1$ and $s_p^2\le2a_p$. The summed $y_p$ terms satisfy the same bound by orthogonality and $\max a_p\le S$. For one use per successor this proves

$$
\sup_{M\ge N}\|L_{N,M}-I\|=O(N^{-1/2}).
$$

The full products starting at any fixed initial arity thus converge in norm to a unitary. The late evolution vanishes even though the cumulative chord time diverges. The comparison with §2 keeps the order, labels and number of uses fixed.

**A different repetition law.** Suppose $S$ stays bounded, $\max a_p\to0$ and $S\to s$ as $N\to\infty$. Put $C=I+(e^{-s}-1)\Pi$. Then for fixed $A$,

$$
L_{N,M}^* A L_{N,M}\ \longrightarrow\ C A C+(1-e^{-2s})\chi(A)\Pi
\quad\text{in the weak operator topology.}
$$

To see this, fix $z$ and replace $w_p$ in the summed increments by $e$, with uniform error $O((S+\sqrt{2S})/\sqrt N)$. All $s_p b_p'$ terms have summed norm at most $\sqrt{2S}\|Y_N z\|=o(1)$. The summed $y_p$ terms lie in $Y_N$ with bounded norm, so their $e$ coefficient tends uniformly to zero. Also $|r_p-\langle e,z_p\rangle|\le\sqrt{2/N}$. Consequently $u_k=\langle e,z_k\rangle$ satisfies $u_k=u_N-\sum_{p=N}^{k-1}a_pu_p+o(1)$ uniformly in $k$. Iterating the difference inequality bounds the accumulated error by the uniform remainder times $\prod(1+a_p)\le e^S$. Thus $u_{M+1}=u_N\prod(1-a_p)+o(1)\to e^{-s}u_N$. The vector $L_{N,M}z$ is $Cz$ plus a bounded vector in $Y_N$ and a norm-null error. The squared norm of the escaping part tends to $\|z\|^2-\|Cz\|^2$ by unitarity and weak escape. Apply §3 and polarize.

For $m_p=\lfloor\kappa\sqrt p\rfloor$ with $\kappa>0$ and $M=\lfloor Ne^t\rfloor$, $t\ge0$, one has $a_p=8\kappa^2/p+O_\kappa(p^{-3/2})$ and $s=8\kappa^2t$. This gives a continuous semigroup, since $\chi$ kills $\Pi$ and the attenuation factors multiply. The visible preparation evolves to $e^{-16\kappa^2t}\omega_e+(1-e^{-16\kappa^2t})\chi$. This conclusion uses a deliberately changed schedule. Its coefficient, the readout algebra and the initial edge are explicit inputs. The exterior character does not identify a particular detector. Neither this irreversible state law nor the reversible mixing of §4 proves an exclusive event on an individual run.

### A scalar test of the ordered product

Start at $z_N=e$ and set $\ell_p=1-\langle e,z_p\rangle$, $\rho_p=1-1/p$. For $q>p$, $D_{p+1}w_q=0$ since $D_{p+1}\le D_q$ and $D_qw_q=0$ by `PHASE_III/Phase3_0050/EdgeProfiles.lean`, lines 8–11. Also $D_{p+1}e=0$ since the parent edge is omitted. Hence
$$
\langle w_q,y_p\rangle=\frac{\lambda_p}{h_p}\frac{\rho_p}{\rho_q},\qquad
\langle e,y_p\rangle=\frac{\lambda_p}{h_p}\rho_p.
$$
Since $z_q-e$ lies in the sum of earlier planes, its pairing with $w_q$ is its pairing with $e$ divided by $\rho_q$. This gives $r_q=\rho_q-\ell_q/\rho_q$. The increment formula of §5 now yields
$$
\ell_{p+1}=
\left(\cos\phi_p-\frac{\lambda_p}{h_p}\sin\phi_p\right)\ell_p
+(1-\cos\phi_p)\frac{\rho_p^2}{1-\lambda_p}.
$$
With one use at every arity this becomes
$$
\ell_{p+1}=(1-12\lambda_p+16\lambda_p^2)\ell_p+8\lambda_p\rho_p^2.
$$
For $N\ge3$ each multiplier belongs to $[0,1]$. Every tail product of these multipliers differs from one by at most $12\sum_{p\ge N}\lambda_p=O(1/N)$. Summing the sources $8/p^2+O(p^{-3})$ therefore gives $\ell_\infty=8/N+O(N^{-2})$. In particular the norm distance between the fully evolved vector and $e$ is $4/\sqrt N+O(N^{-3/2})$. This shows that the operator tail estimate has the correct order. The accompanying rational control compares this recurrence with Gram updates on the unnormalized directions $h_p y_p$, including repeated and skipped steps.

## Source locators

* `PHASE_III/Phase3_0148/GenesisResponseOrder.lean`, `p3go_response_direction`, `p3go_response_cone_pin_independent`. `PHASE_III/Phase3_0152/PrimitiveWordEval.lean`, `p3ps_word_existing`. `PHASE_III/Phase3_0130/ArityCofinality.lean`, lines 10–21.
* `PHASE_III/Phase3_0199/GenesisFoilAdjacentTransport.lean`, lines 45–118, and `Phase3_0200/FoilNativeFlow.lean`, lines 14–35. `Phase3_0201/FoilO4GlobalClock.lean`, `ff_o4_global_commutator_two_modes`, `ff_o4_global_commutator_square`. See Paper H, `CLOCKS.md`, §§1–2 for the chord and phase conventions.
* Under `PHASE_II/`, `RESEARCH_R249_GENERAL_BLOCKS/R249_AncestorInvariance.lean`, lines 25–39, `R249_BlockPairing.lean`, lines 83–108 and 136–151. `RESEARCH_R248_GENERAL_ARITY/R248_AncestorInput.lean`, lines 72–105. The edge drop is parent minus child by `Interfaces/LocalGlobalBridge/Rootless_Global/G0j36ConstructiveLimitPotential.lean`, lines 155–158. See also G592, lines 56–84.
* Under `PHASE_III/`, `Phase3_0002/Arity.lean`, line 80, `Phase3_0050/EdgeProfiles.lean`, lines 56–97 and 149–176, `Phase3_0154/ExteriorEdgeDecoding.lean`, lines 30–63. See G537, `omegaHaarAnchorLE_common`, for directedness and `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/InvariantState/OmegaEscapingEdges.lean`, lines 42–62, for omitted edges and nesting. The new estimates, limits and interpretation are analytical. The finite identities are distinguished in the [draft index](README.md).
