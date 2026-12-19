# Can the count be Minkowski time?

**Analytical results on the CL-23 algebra, source revision `b958a992e8235a604a8268c74121b111e19ee896`.** The binary clock of `knowledge/reports/PAPER_G/dynamics/GLOBAL.md` cannot be the exact time component of a continuous Poincaré action at nonzero speed. Nevertheless it is approximable on every bounded time interval by positive-energy Poincaré actions on the very same norm algebra. These actions have a common vacuum vector. Locality imposes a further obstruction even on subalgebras. The proofs below use ordinary complex Hilbert space theory and have no Lean certificate.

Throughout, the Poincaré group means $\mathbb R^{1+3}\rtimes SO^+(1,3)$, with $p\cdot x=p^0x^0-\mathbf p\cdot\mathbf x$. We exclude time reversal. Compare [Fewster and Rejzner](https://arxiv.org/pdf/1904.04051), A3 and A4, for spacelike commutation and covariance of a local net.

## 1. Two opposite boosts rule out every nonconstant precompact time orbit

Let $\tau_x$ represent translations by linear isometries on a normed space and $B_r$ represent boosts by linear isometries. Assume $B_r\tau_x B_{-r}=\tau_{\Lambda_r x}$. Require boosts to be norm continuous on each element, including for automorphisms of a norm algebra. Write $\alpha_t=\tau_{te_0}$, $v_\pm=\Lambda_{\pm r}e_0-e_0$, and $d_r(a)=\sup_u\|(B_r-I)\alpha_u a\|$. Isometry gives $d_{-r}(a)=d_r(a)$. For every $t$,

$$
\|\tau_{tv_\pm}a-a\|=\|B_{\pm r}\alpha_t B_{\mp r}a-\alpha_t a\|\le 2d_r(a).
$$

Since $v_++v_-=2(\cosh r-1)e_0$ and $v_+-v_-=2\sinh r\,e_1$, for every $r\ne0$ and $s\in\mathbb R$,

$$
\max_{\mu=0,1}\|\tau_{se_\mu}a-a\|\le 4d_r(a).
$$

If the time orbit of $a$ is relatively norm compact, a finite net and isometry give $d_r(a)\to0$. Thus $a$ is fixed in the boost plane, hence by all translations when all boost directions are available. For a norm-one eigenoperator of frequency $\omega\ne0$, taking $s=\pi/|\omega|$ forces $\|B_r a-a\|\ge1/2$ at **every** nonzero rapidity. This uses neither spectrum nor vacuum hypotheses. The test probes times of order $r^{-2}$ for small rapidity.

In CL-203 every polynomial evolves by conjugation with a finite diagonal phase matrix extended by the identity. Its orbit lies in the continuous image of a finite torus. Norm density and isometry give relative compactness for every element, even for incommensurate energies and arbitrary real sequences replacing $\omega j$. The rank-one observable $|X_1\rangle\langle X_0|$ already violates the test at $\omega\ne0$. At zero speed and nonzero exterior energy the dyad from $X_0$ to an exterior unit vector does so. The obstruction applies to a time-equivariant isometric embedding in a larger algebra as well, provided the same time action and boost continuity on the orbit are retained. A single discrete boost subgroup need not supply rapidities approaching zero. An internal clock can coexist with a different physical time.

**The approximation cost.** For a norm-one transition $a$ let $\epsilon_n(t)=\|\alpha^n_t a-e^{i\omega t}a\|$ for any covariant approximating actions. Set $s=\pi/|\omega|$ and $t=s/[2(\cosh r-1)]$. In the first estimate replace the uniform bound by $2\|B^n_r a-a\|+2\epsilon_n(t)$ for each sign, inserting the trial eigenphase and using isometry. Adding the two displacements gives

$$
2-\epsilon_n(s)\le4\|B_r^n a-a\|+4\epsilon_n(t).
$$

For convergence on every bounded time interval the boost displacement therefore has lower limit at least $1/2$ at each fixed $r\ne0$. Joint equicontinuity at zero fails on this transition. The two limits cannot be interchanged.

## 2. What the forward cone implies

For a strongly continuous unitary Poincaré representation assume the joint translation spectral measure $E$ is supported on $p^0\ge|\mathbf p|$. Put $P_*=E(\{0\})$. On $\operatorname{ran}(I-P_*)$ the spectral measures of time and of translation in any one spatial direction are absolutely continuous with respect to Lebesgue measure.

Indeed for each nonzero cone point the two boosted coordinates $p^0\cosh r+p^1\sinh r$ and $p^1\cosh r+p^0\sinh r$ are nonconstant, with derivative vanishing at most at an isolated point. The preimage of a null Borel set is null by local inversion off that point. On a vector orthogonal to $\operatorname{ran}P_*$, integrate the expectation of the boosted coordinate spectral projection for that set over a finite rapidity interval around zero. Joint spectral covariance and Tonelli give zero by the preceding calculation. The integrand is nonnegative and continuous by strong continuity of boosts, hence vanishes at zero. In particular no positive energy eigenvector survives, even if its own span is allowed to move under boosts. Polarization and the Riemann–Lebesgue lemma give

$$
U(se_\mu)\longrightarrow P_*\quad\text{weakly as } |s|\to\infty .
$$

This allows sharp invariant mass. A continuous energy distribution on a single mass hyperboloid is a basic example.

## 3. Positive-energy approximants on the whole response algebra

Let $A=C^*(I,P_a)\subset B(W)$ be the represented complex sector algebra at a fixed pin, with $W$ the complex edge Hilbert space. The edge basis and the sector family are countable by the node, finite word and label descriptions. CL-23 supplies $\mathcal K(W)\subset A$ and $[A,A]\subset\mathcal K(W)$. For every $\omega>0$, $b\ge0$, there exist strongly continuous unitary Poincaré representations $U_n$ on $W$ with spectrum in the forward cone, unique translation-invariant line $\mathbb C X_0$, and point-norm continuous adjoint actions preserving $A$, such that for every $a\in A$ and finite $T$,

$$
\sup_{|t|\le T}\|\operatorname{Ad} U_n(te_0)(a)-\alpha^{\omega,b}_t(a)\|\longrightarrow0.
$$

Here $\alpha^{\omega,b}$ denotes exactly the CL-203 binary flow. The group representations, mass and identifications below are **additional choices**.

**A block decomposition.** Write $t_0$ for the outgoing child of the chosen binary side site and $t_{j+1}$ for the first child of $t_j$. Keep as one block the closed span $L$ of the outgoing binary arm $X_j$ and one auxiliary binary first-child Haar mode $Y_j$ at the second child of each ray node $t_j$. The latter nodes lie off the ray. Distinct binary block roots give orthogonal unit modes. Each fixed sector projection is a single scalar on $X_j,Y_j$ for all sufficiently large $j$. Indeed both are fixed by any earlier binary frontier at $t_k$ for $k\le j$ by block containment. Take $k$ at least the sector bound and apply the outside-binary lemma to that entire frontier range. Thus each generator is scalar on $L$ modulo finite rank, including its cross terms by self-adjointness.

On $L^\perp$ the compressions $T_i$ of the enumerated generators are positive contractions, projections modulo compacts, commuting modulo compacts. Construct commuting projections $Q_i$ with $T_i-Q_i$ compact. Given the earlier $Q$'s, set $R=\sum_F F T_i F$ over their finite joint cells. Then $R-T_i$ is compact because every $[F,T_i]$ is compact. Round $R$ at $1/2$ by spectral calculus to obtain $Q_i$. The rounding error is a bounded Borel function of $R$ times the compact $R-R^2$.

Take a dense sequence and let $V_n$ span the projections of its first $n$ vectors onto the joint cells of $Q_1,\ldots,Q_n$. These spaces are finite dimensional, increasing and have dense union. In $V_n\ominus V_{n-1}$ choose a basis diagonalizing the first $n-1$ projections. For each fixed $i$, $Q_i$ is therefore diagonal with bits up to finite rank. No joint eigenbasis of the whole infinite family was assumed.

Partition this basis into infinite blocks so each bit is block-constant up to finitely many exceptions **globally**. At stage $n$ take the least unused index. Choose its longest initial bit prefix of length at most $n$ shared by infinitely many unused indices. Take the index and an infinite subsequence in that cell whose bit strings converge coordinatewise, leaving infinitely many unused. Existence follows by repeated binary subdivision and diagonal extraction. Every index is eventually used. At fixed prefix length $i$ there are only finitely many early stages and finitely many indices chosen from cells after those cells become finite. At every other stage the first $i$ bits are constant throughout the block. Each exceptional block has only finitely many deviations in bit $i$. This proves the claim. A finite remainder space could instead be absorbed in $L$.

Consequently $P_i=D_i+K_i$ with each $D_i$ scalar on every block and $K_i$ compact. **Any** strongly continuous blockwise unitary representation acts on $A$ by point-norm continuous conjugations. Indeed $D_i$ stays fixed, conjugation preserves compacts and is norm continuous there by finite-rank approximation. Use the inverse action and density for all of $A$.

**Mass shells and observable error.** Split off $X_0$ as a trivial representation. Identify each remaining infinite block unitarily with the scalar shell space $L^2(p^2=m^2,p^0>0,d^3\mathbf p/(2p^0))$ and use

$$
(U(x,\Lambda)f)(p)=e^{ip\cdot x} f(\Lambda^{-1}p).
$$

The shell measure is invariant by the boost Jacobian $p'^0/p^0$. The group law follows by invariance of the pairing. Compactly supported continuous functions give strong continuity by dominated convergence, then density and finite sums suffice. Take $0<m<\min(\omega,b)$ when $b>0$. At $b=0$ use the massless shell, omitting its tip. The only invariant translation vectors are on the chosen vacuum line.

Choose $\eta_n\downarrow0$ with $2\eta_n<\omega$ and $\eta_n<\omega-m$. Map **all** $X_j$, $j\ge1$, to unit packets with one common angular mode and uniform energy distributions on the disjoint bands $[\omega j-\eta_n,\omega j+\eta_n]$. In energy and angle coordinates the measure is $\tfrac12\sqrt{E^2-m^2}\,dE\,d\Omega$, so inverse square-root weighting of the density realizes these packets. Map the first $n$ vectors of a fixed blockwise basis of the arm complement to packets within $\eta_n$ of $b$, taking independent angular modes orthogonal to the arm packets in case of overlap. Infinitely many angular modes remain, so complete these identifications to unitaries on each block.

Writing $Q$ for the original arm projection and $U_n(te_0)=e^{itH_n}$, disjoint supports give for $j>0$

$$
QH_n X_j=\omega j X_j,\qquad
QU_n(te_0)X_j=e^{it\omega j}\operatorname{sinc}(\eta_n t)X_j,
\quad \operatorname{sinc} z=\sin z/z,\quad\operatorname{sinc}0=1.
$$

The vacuum is fixed. The difference from the ideal unitary on inputs from the whole arm has norm at most $|t|\eta_n/\sqrt3$ by disjointness, the second moment and $|e^{iu}-1|\le |u|$. On each prescribed exterior basis vector the error is at most $|t|\eta_n$. Thus convergence is strong, locally uniform in time. Conjugations converge locally uniformly in norm on each compact by finite-rank approximation. Since both evolutions fix all $D_i$, this proves the claimed convergence on $A$. Yet for each fixed $n,j>0$ the vector error tends to $\sqrt2$ at large times. Compression reproduces the first moment and loses exact phase coherence.

## 4. Locality still rules out vacuum excitations

In **any** such positive-energy Poincaré representation on $W$ with a unique translation-invariant line spanned by a unit vector $\Omega$, let $B\subset A$ be a translation-invariant unital C*-subalgebra satisfying $\|[\tau_{se_1}(a),c]\|\to0$ for all $a,c\in B$ as $s\to+\infty$. This property follows from translation covariance of the net, spacelike commutation for bounded local regions and norm density of local observables. Then $B\Omega\subset\mathbb C\Omega$.

If a compact $k\in B$ satisfies $k\Omega\ne0$, Section 2 and compactness give $\tau_{se_1}(k^*k)\to\|k\Omega\|^2P_*$ weakly. Hence $P_*$ commutes with $B$ and the claim follows. Otherwise every compact in $B$ kills $\Omega$. Since $[a,c]d$ is compact in $B$ for every $a,c,d\in B$, the representation on $\overline{B\Omega}$ is abelian. There $a\Omega\mapsto a^*\Omega$ is an antiunitary involution commuting with time translations. It reverses the energy generator, so positivity forces zero energy. The cone makes this precisely the translation-invariant space.

For $A$ itself the contradiction already follows from the invariant vacuum projector and a rank-one transition out of the vacuum. A nontrivial local vacuum theory needs a change of observable realization or assumptions. The result does not cover arbitrary inequivalent representations or imply the failure of every continuum limit.

## Source boundaries

* `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Kinematics/Task10Affine.lean`, lines 154–189, and `Task25Final.lean`, lines 83–99, concern affine kinematics. `Task16PositiveFrequency.lean`, lines 81–132, gives translation of a real massless solution space. `Task16Mass.lean`, lines 184–201, accommodates every real mass coefficient. None supplies the shell identifications above.
* Native `Interfaces/LocalGlobalBridge/Rootless_Global/G719HaarDiracCore.lean`, lines 11–65, and `PHASE_III/Phase3_0092/WaveCore.lean`, lines 10–42, give finite-potential Dirac and wave identities. `PHASE_III/Phase3_0163/GenesisMassTransport.lean`, lines 149–192, tests the actual two rates against one transport. An exact finite oscillating plane would fail Section 1 if identified with a continuously boosted time orbit.
* Countability uses `GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean`, lines 823–826, `GlobalOmega/FreeResponse/Rootless_Global/G0bEnergyDomain.lean`, line 9, and `Interfaces/LocalGlobalBridge/Rootless_Global/G537HaarAnchoredStageOrder.lean`, line 10. Relative to `PHASE_III/` use `Phase3_0120/BranchAccess.lean`, `p3dr_outside_binary_expr`, `Phase3_0172/GenesisLateralNormObstruction.lean`, lines 72–121, and `Phase3_0103/BinaryBlockReadout.lean`, lines 23–32 and 77–83. Relative to `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/` use `EdgeCStar/OmegaEdgeCStarCore.lean`, lines 61–65 and 169–175, and `CompactIdeal/OmegaCompactClosure.lean`, lines 18–45.
* For the momentum representation see E. Wigner, [*On Unitary Representations of the Inhomogeneous Lorentz Group*](https://www.math.utoronto.ca/mgualt/courses/25-QM/docs/Wigner-1939.pdf), 1939, pp. 185–188, equations (53)–(59a). The block construction, approximation and obstruction arguments are analytical deductions here. No claim of historical priority is made.
