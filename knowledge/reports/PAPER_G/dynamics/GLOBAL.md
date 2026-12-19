# CL-203 · A global flow and its full ground-state space

**Analytical extension on the actual CL-23 carrier.** The finite commutators and a real ground inequality are treated in [CL-202](binary/README.md). The complex time group, norm completion and state classification below are arguments in ordinary operator theory. They have no new Lean certificate here.

Let $W$ be the complex Hilbert space of oriented edges at a fixed pin, $A=C^*(I,P_a:a\text{ a sector})\subset B(W)$, and $\mathcal K=\mathcal K(W)$. We use three [integrated results](types/README.md): the faithful response action, $\mathcal K\subset A$ and commutation modulo $\mathcal K$. The ring-quotient identity gives the algebraic commutation. The ordinary compact ideal is norm closed, so the C*-quotient is abelian. Write $q:A\to A/\mathcal K$ for its quotient map. $W$ is infinite dimensional, as witnessed by the arm modes.

## 1. A flow on the whole norm algebra

Fix one **binary** outgoing arm at a legal lateral site, hence a side node. In $W$ write $K=\overline{\mathrm{span}}\{X_j\}$, $E_j=|X_j\rangle\langle X_j|$. For each finite complex polynomial $a$ in the sector projections there is a $k(a)$ such that

$$
[E_j,a]=0\quad(j\ge k(a)).
$$

Indeed [the ray lemma](../../../../PHASE_III/Phase3_0172/GenesisLateralNormObstruction.lean) gives an eventual scalar on the modes for each native expression. Applying it also to the adjoint makes the line reducing. The explicit CL-202 threshold handles both at once. For arbitrary complex coefficients take the maximum threshold of the finitely many monomials. CL-23 transports the unit dyads and the intertwining to $W$.

For a real frequency $\omega$ and a real complementary energy $b$, define the self-adjoint operator

$$
H_{\omega,b}X_j=\omega jX_j,\qquad
H_{\omega,b}|_{K^\perp}=bI.
$$

Its domain consists of the vectors with $\sum_j|\omega j\langle X_j,\xi\rangle|^2<\infty$ by [the diagonal argument](TIME.md). Write $U_t=\exp(itH_{\omega,b})$ and $\alpha_t(a)=U_t a U_t^*$. For every polynomial $a$ and $k\ge k(a)$ set

$$
F_k=\sum_{j<k}(\omega j-b)E_j,\qquad
V_{t,k}=I+\sum_{j<k}(e^{it(\omega j-b)}-1)E_j.
$$

$V_{t,k}$ is a unitary in $A$. The tail of $e^{-itb}U_t$ commutes with $a$ since it is a strong limit of uniformly bounded diagonal phase operators on reducing lines, with the identity elsewhere. Thus for **all** real $t$,

$$
\alpha_t(a)=V_{t,k}aV_{t,k}^*,\qquad \delta(a)=i[F_k,a].
$$

Consequently $\alpha_t$ preserves the polynomial algebra. Its inverse is $\alpha_{-t}$. Density and isometry extend point-norm continuity to $A$. The norm generator is defined where the difference quotient converges in norm. The displayed derivative holds on a dense domain. At $(\omega,b)=(1,0)$ it is $i$ times the transported native derivation there. For the off-diagonal matrix unit $E_{1,0}=|X_1\rangle\langle X_0|$ one gets $\alpha_t(E_{1,0})=e^{it\omega}E_{1,0}$, so the action is nontrivial at $\omega\ne0$. Every $U_t$ fixes $X_0$.

**What is shared.** On finite mode dyads the global and arm flows agree. Wherever a polynomial maps the finite arm to itself with the indicated arm action, conjugation restricts to that action's conjugate. No invariance of $K$ under all of $A$ is possible since $A$ contains all rank-one maps and $K^\perp\ne0$ (for instance the other buffer arm is orthogonal). In fact no member of $A$ can restrict to $S$ on this arm. Each finite polynomial acts as a scalar on all sufficiently high $X_j$, giving error at least one against $X_{j+1}$. Norm approximation would preserve this lower bound. Also $N$ is unbounded. The algebra of observables, its unbounded implementing operator and its derivation therefore have different types. The flow on $B(W)$ is strongly continuous on vectors for each observable. Point-norm continuity there fails for $\omega\ne0$, for example on the partial isometry $X_j\mapsto X_{2j}$ extended by zero, at $t_j=\pi/(|\omega|j)$.

**Remaining freedom.** Any real sequence of diagonal energies in place of $\omega j$ gives the same finite stabilization argument. The equal increments follow only after imposing the shift law. The zero exterior energy in the native derivation comes from summing just the arm cells. Adding $b$ outside is a separate choice. The [ternary calculation](TERNARY.md) gives a fixed projection invalidating the same constant-exterior construction at nonzero speed on a specified ternary arm.

## 2. A universal obstruction on this norm algebra

Every point-norm continuous real one-parameter automorphism group of $A$ induces the **identity** on $A/\mathcal K$. First, every nonzero closed ideal contains $\mathcal K$. Sandwich a nonzero element between two suitable rank-one maps, then multiply by arbitrary rank-one maps and close. Hence every automorphism preserves $\mathcal K$. In the abelian quotient two distinct projections have distance one. Indeed their difference squared is a nonzero projection. Each $q(P_a)$ thus follows a constant continuous path. These projections and the unit generate the quotient.

It follows that each state lifted from the quotient passes the [ground criterion](TIME.md) for **every** such group, since $q(\delta(a))=0$ on its derivative domain. Moreover it satisfies the finite-temperature KMS boundary condition at every inverse temperature: the constant function with value $f(xy)$ has boundary values $f(x\alpha_t(y))=f(\alpha_t(y)x)=f(xy)$. This carries no temperature information.

There are at least two such states with explicit native restrictions. For each of [CL-182](../state/README.md) and [CL-196](global/README.md), assign its zero or one values to the sector generators. Every finite set of generators has a simultaneous unit eigenvector with those values: use the incoming edge of a common envelope, or a unit vector in a sufficiently late binary spine cut. The CL-23 intertwiner `omega_complex_response_intertwine` transports these simultaneous eigenvectors and the isometric embedding preserves their unit norms. Evaluation of a complex polynomial at the assigned values is its eigenvalue on this vector. This bounds its modulus by the polynomial's operator norm, gives independence of presentation and extends by continuity to a character on $A$. The two characters differ on a spine projection. Each kills $\mathcal K$: a character cannot be injective on the noncommutative simple compact ideal, and every nonzero closed ideal there contains all rank-one maps. These states cannot be restrictions of normal states on $B(W)$ since they vanish on every finite-rank projection. Their cyclic von Neumann algebras are scalar. An interior mixture has cyclic algebra $\mathbb C\oplus\mathbb C$, because a spine projection separates the two coordinates. This is compatible with $A''=B(W)$ in the original representation.

## 3. Exact selection for the binary flow

Take $\omega>0$, $b\ge0$ and let $Z=\ker H_{\omega,b}$. The ground states on $A$ are exactly

$$
f(a)=\operatorname{Tr}(\rho a)+\psi(q(a)),\qquad
\rho\ge0,\quad\operatorname{ran}\rho\subset Z,\quad
\psi\ge0,\quad\operatorname{Tr}\rho+\psi(1)=1 ,
$$

where $\rho$ is trace class. Here a normal state means a restriction of a normal state of the concrete $B(W)$.

**Proof.** Restrict $f$ to the compacts. Its rank-one values define a bounded positive form, hence a positive operator $\rho$. Sums of diagonal values over finite orthonormal sets are at most one by the projection test, so $\rho$ is trace class. The trace formula holds first for finite rank operators and then for compacts by density (compare [Peterson, §3.3, Exercise 3.3.7](https://math.vanderbilt.edu/peters10/teaching/spring2020/OperatorAlgebras.pdf)). For $a\ge0$ and a finite-rank projection $R$, $0\le a^{1/2}Ra^{1/2}\le a$. Taking $R$ strongly up to the identity shows $\operatorname{Tr}(\rho a)\le f(a)$ by summability in a spectral decomposition of $\rho$. The positive remainder vanishes on the ideal and therefore factors through $q$.

For each positive-energy unit eigenvector $y$ with energy $e$, the observable $L=|X_0\rangle\langle y|$ lies in $A$ and satisfies $\delta(L)=-ieL$. The ground test forces $-e\langle y,\rho y\rangle\ge0$, so $\rho y=0$. Such eigenvectors span a dense subspace of $Z^\perp$. Conversely for every unit vector $x\in Z$ and $a$ in the derivative domain, differentiation of $\alpha_t(a)x=U_t ax$ gives the nonnegative test $\langle ax,H_{\omega,b}ax\rangle$. Positive trace mixtures and quotient functionals preserve it. This proves both directions.

* At $b=0$ the lowest space is $\mathbb C X_0\oplus K^\perp$. The native choice has many normal ground states.
* At $b>0$ the only normal ground state is $v_0$. Selecting positive exterior energy and normality is additional input. For any complex state with $f(E_0)=1$, Cauchy–Schwarz kills terms with $I-E_0$ at either end. Thus $f(a)=f(E_0aE_0)=v_0(a)$, the complex analogue of [CL-198](algebra/README.md).
* In either case the quotient states remain. The algebra by itself supplies no unique spectral vacuum.

The distinction also affects temperature. In the constant-exterior model $K^\perp$ contains the other infinite orthogonal arm by `ff_buffer_arms_orthogonal` in [GenesisBilateralBuffer](../../../../PHASE_III/Phase3_0172/GenesisBilateralBuffer.lean). At any finite positive inverse temperature the ordinary Gibbs trace diverges. More strongly, a KMS state at that temperature must vanish on the compact ideal. For unit eigenvectors $x,y$ of energies $e_x,e_y$, apply the KMS identity $f(AB)=f(B\alpha_{i\beta}(A))$ to $A=|x\rangle\langle y|$, $B=A^*$. Their diagonal masses obey $f(P_x)=e^{-\beta(e_x-e_y)} f(P_y)$. Infinitely many orthogonal vectors at energy $b$ force the common mass to vanish and hence every eigenvector mass to vanish. Positivity then kills all compacts. Thus the finite-temperature states for this flow are precisely the quotient states. This comparison concerns the full norm algebra with constant exterior energy. The geometric weights on a separate Haar sector or the one-arm Gibbs trace have different multiplicities.
