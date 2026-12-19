# Which clocks survive a common limit?

Analytical deductions at `b958a992e8235a604a8268c74121b111e19ee896`. We use the actual adjacent response planes. In one construction a common finite history yields an unbounded continuous frequency distribution on moving probes, while **every fixed observable on the sector algebra has trivial limiting dynamics**. This distinction matters before invoking a spacetime interpretation.

## 1. An exact synchronization test

Use arity $Q=q+2$ and a reference arity $P=p+2$. Write

$$
\lambda_Q=(Q-1)/Q^3,\quad h_Q=\sqrt{\lambda_Q(1-\lambda_Q)},\quad
d_Q=4h_Q,\qquad \theta_Q=4\arcsin\sqrt{\lambda_Q}.
$$

The commutator on the unit angle mode has norm $h_Q$. The displacement norm of one double response on that plane is $d_Q$. In the oriented real chart $z=x+iy$, the double response multiplies $z$ by $e^{-i\theta_Q}$. For $t\ge0$ use $m_P(t)=\lfloor t/d_P\rfloor$ double steps. For negative times use inverse powers and the odd extension of the count. The floor is a comparison prescription. Each finite run uses an integer count.

For any $P,Q\to\infty$, the observed multipliers converge uniformly on compact time intervals to $e^{-i\omega t}$ **if and only if** $P/Q\to\omega$ for a finite $\omega\ge0$. Indeed put $r=\theta_Q/d_P$. Then

$$
\sup_{|t|\le T}|m_P(t)\theta_Q-\omega t|\le \theta_Q+T|r-\omega|,
\qquad r/(P/Q)=(Q\theta_Q)/(P d_P)\to1.
$$

Conversely the multipliers differ from $e^{-irt}$ by at most $\theta_Q$. If $|r-\omega|\ge\epsilon>0$ along a subsequence, $t=\pi/|r-\omega|\le\pi/\epsilon$ separates the latter multiplier from the target by two. This tests the full oriented chart, recoverable also from actual base reads for two inputs $1,i$. A single real cosine does not distinguish reversal. For growing families the same estimate and converse hold with suprema over channels if $\min Q\to\infty$, using the **absolute** rate error. Relative error alone can fail for diverging target rates.

Thus $Q=P+1$ synchronizes and $Q=2P$ runs at half speed on the same tick count, as already seen in CL-94. Equal limiting rates between two channels at a common nonzero speed require asymptotically equal arities. Different rates are compatible with one time parameter. There is no derivation here of which channels must advance together. Reversing the word or conjugating the complex coordinate reverses the signed frequency. The complexification of a real rotation contains both signs. The positive branch below uses the displayed orientation.

## 2. One actual history at each finite stage

Fix a pin and a finite list of desired arities. Choose distinct child labels $b_j$ at one node $u$ and let $v_j$ be the corresponding children. At $v_j$ use the R249 base $a_j$ of arity $Q_j$ and the deeper anchor $d_j'$ at one admitted child of $v_j$ with arity $Q_j+1$. Here $d_j'$ denotes an anchor, while $d_Q$ denotes a real clock increment. Both anchors are below the enclosure $e_j$ at $v_j$ of arity $Q_j+1$. This follows for the base by the root and arity condition, and for the deeper anchor by the single admitted step. Arity $Q$ uses internal index $Q-2$.

Write $P_a$ for the sector projection. Thus $P_{e_j}P_{a_j}=P_{a_j}$ and $P_{e_j}P_{d_j'}=P_{d_j'}$. For $i\ne j$ sibling disjointness gives $P_{e_i}P_{e_j}=0$. Form the adjacent mode $w_j$ at pin $v_j$ and rebase to the common pin. Rebasing preserves the pairing, intertwines both projections and commutes with the response. The mode has norm one and $P_{a_j}w_j=w_j$. Its companion $y_j=[P_{a_j},P_{d_j'}]w_j/h_{Q_j}$ also lies in the enclosure, and the chart pairing makes $w_j,y_j$ orthonormal. The mode identity gives the rotation of §1 on this plane. Indeed $P_{d_j'}w_j=\lambda_{Q_j}w_j-h_{Q_j} y_j$ by the compressed eigenvalue equation. Thus $R_{a_j}R_{d_j'}w_j=(2\lambda_{Q_j}-1)w_j+2 h_{Q_j} y_j$ with $R_a=2P_a-I$. The corresponding unit complex multiplier is $-e^{-2i\arcsin\sqrt{\lambda_{Q_j}}}$.

Each reflection acts by minus identity off its enclosure. Hence

$$
V=\prod_j(R_{a_j} R_{d_j'})^2
$$

is a single history on the common carrier. Its factors commute since they are identities off mutually orthogonal enclosures. Its powers run all the indicated clocks with one count. One can include an extra reference pair at $P$ to read the tick. The parallel grouping, placement and repetition are choices. This supplies no autonomous scheduling law. A finite history on the completed carrier also requires a separate approximation argument to count as a finite substrate construction.

**Finite arithmetic for the restricted histories.** The active-plane calculation itself admits a finite rational realization. In the basis $w,w'=[P_a,P_{d'}]w=h_Q y$ write $g=h_Q^2$ and $l=\lambda_Q$. Since $w'=lw-P_{d'}w$ and $P_{d'}^2=P_{d'}$, we get

$$
G=\operatorname{diag}(1,g),\quad P_a=\operatorname{diag}(1,0),\quad
P_{d'}=\begin{pmatrix}l&-g\\-1&1-l\end{pmatrix},\quad
R_aR_{d'}=\begin{pmatrix}2l-1&-2g\\2&2l-1\end{pmatrix}.
$$

All entries are rational. Each word uses finitely many rational operations. For rational $t\ge0$, determine the count by $16m^2 h_P^2\le t^2<16(m+1)^2 h_P^2$ using integer arithmetic after clearing denominators. A rational target $x+ib$ can be prepared to error at most $h_Q$ as $xw+\operatorname{sgn}(b)\lfloor |b|/h_Q\rfloor w'$ by the same squared comparisons. The error stays bounded by this value for every power by the Gram isometry. Even summing over the grid of §3 with $n$ angular copies per cell gives total norm error $O(n^{5/4}n^{-3/2})=O(n^{-1/4})$ for these rational targets. This realizes the restricted coordinate dynamics with finite data. It leaves the construction of the ambient completion, limiting packets and choice of scaling logically separate.

**Control on fixed observables.** Pass to the CL-23 complex edge realization $W$ with sector algebra $A=C^*(I,P_a)$. Enumerate the countable sector generators. At stage $n$ enclose the first $n$ anchors and all preceding stage enclosures under a common upper anchor $a$ by finite directedness. Use the root $u$ of $a$ and choose labels $b_j$ outside the admitted alphabet of $a$. Then $P_a P_{e_j}=0$ regardless of their arities. Consequently the history $V_n$ fixes the range of each of the first $n$ projections pointwise. It is unitary, so it commutes with each such projection. Density of polynomials and isometry give

$$
\forall x\in A,\qquad
\sup_{m\in\mathbb Z}\|V_n^{-m}xV_n^m-x\|\longrightarrow 0.
$$

Writing $F_n$ for the sum of the stage enclosure projections, we also have $\|(x-gEscape(x)I)F_n\|\to0$. Indeed each nonconstant monomial in a fixed polynomial eventually kills the range of $F_n$, and Paper G's exterior character kills all sector generators. Every normalized vector in this range therefore has expectation tending on $A$ to the same character, also after evolution for any count. The stage projections are mutually orthogonal across stages, so $\sup_m\|(V_n^m-I)\xi\|\le2\|F_n\xi\|\to0$ for every fixed Hilbert vector by square summability. These conclusions concern this placement rule.

## 3. A continuum on moving probes

Let $P=n^2$, $1\le k\le\lfloor n^{3/2}\rfloor$, $Q_{nk}=\lceil n^3/k\rceil$, $n\ge2$. Identify each oriented chart with one complex coordinate. Embed these coordinates isometrically as $\sqrt n$ times the indicators of $((k-1)/n,k/n]$ in $L^2(0,\infty;dE)$. Call the range projection $D_n$. It converges strongly to identity by approximation with continuous compactly supported functions. For $E$ in cell $k$,

$$
|P/Q_{nk}-E|\le n^{-1}+k^2/n^4\le 2/n.
$$

Here $Q\theta_Q/4=1+O(Q^{-1})$ and $P d_P/4=1+O(P^{-1})$ directly from the formulas in §1. Since $Q_{nk}\ge n^{3/2}$ and $P/Q_{nk}\le\sqrt n$, the absolute rate error against $E$ is uniformly $O(n^{-1})$. The difference between the embedded sampled action on $D_n f$ and $e^{-itE}f$ in norm is bounded by

$$
\|(I-D_n)f\|+O_T(n^{-1})\|f\|,\qquad |t|\le T.
$$

Thus these moving preparations and reads give the Schrödinger group of positive multiplication by $E$ on the domain $Ef\in L^2$. The unitary group acts on all of $L^2$. The generator has spectrum $[0,\infty)$ and no vacuum eigenvector. There is no convergence uniform in time or operator norm on the whole Hilbert space in this assertion. The limit bypasses the precompact-orbit obstruction because the resolved packets spread over increasingly many frequencies. Fixed observables still satisfy §2.

A distinct calibration $Q_{nk}=P$ for every cell yields the constant generator $I$ in the same embedding. Taking $\lceil 2n^3/k\rceil$ yields $E/2$. Replacing $k/n$ by $\sqrt{m^2+(k/n)^2}$ for fixed $m>0$ in the prescription $Q=\lceil P/\text{frequency}\rceil$ gives a gapped dispersion by the same estimate, since this function has slope at most one. Use these formulas for all sufficiently large $n$ so that every arity is at least two. These choices exhibit freedom even after the clock unit is fixed.

## 4. Moving observables and the energy sign

On complexification the eigenvector $(w_j-iy_j)/\sqrt2$ carries $e^{-i\theta_{Q_j}}$. Its conjugate carries $e^{i\theta_{Q_j}}$. For the chosen first branch let $J_n$ map the normalized cell indicators to those unit eigenvectors and vanish off $D_n$. Then $J_n^*J_n=D_n$. A moving compact observable has a precise realization in the quotient of bounded sequences in $A$ by norm-null sequences,

$$
\Phi(K)=[J_n K J_n^*],\qquad K\in\mathcal K(L^2(0,\infty)).
$$

All entries belong to $A$ by the CL-23 compact inclusion and its companion CR-dot-ebd99617. This is an isometric star homomorphism since $D_n K D_n\to K$ in norm by finite-rank approximation, and the error in a product is bounded by $\|K(I-D_n)L\|\to0$ for compact $K,L$. By §2 every constant sequence $x\in A$ multiplies this copy from either side by $gEscape(x)$. Write $M_t f=e^{-itE}f$. The embedded actions $J_n^*V_n^{m_P(t)}J_n$ converge strongly to $M_t$ uniformly on finite time windows, and likewise for the adjoints. Approximating $K$ by finite rank therefore gives

$$
[V_n^{-m_P(t)} J_n K J_n^* V_n^{m_P(t)}]=\Phi(M_t^* K M_t).
$$

This defines a continuous time action on the displayed copy, even though rounding need not give a group on arbitrary sequences. No intrinsic rule selecting this copy has been proved.

A comparison variant adjoins one stationary unit vector in a separate unused sibling enclosure at each stage. Include this enclosure in $F_n$ and in the subsequent directedness step, and take any adjacent unit mode there without applying its reflections. The proof extends with $D_n$ replaced by $1\oplus D_n$ and generator $0\oplus E$. Its simple zero eigenvalue is supplied by the extra mode. One could achieve the stationary line even with an active extra pair whose arity grows as $n^4$, by §1. Two extra modes yield a degenerate ground space.

One can also repeat each massless cell in $n$ independent angular channels using the first $n$ vectors of a chosen orthonormal basis of $L^2(S^2,d\Omega)$. The estimate holds with the product projection. The resulting space with measure $dE\,d\Omega$ identifies with the future null shell by $p=(E,E\hat u)$ and multiplication of amplitudes by $\sqrt{2/E}$ for $d^3\mathbf p/(2E)$. The shell representation in [the covariance comparison](POINCARE.md) then acts on this limit, fixing any added stationary line. The spatial directions, multiplicities and boosts are supplied. Locality, a quantum field and a semiclassical parameter remain separate questions.

## 5. Control using a shared sibling word

CL-95 gives a different simultaneous test. For a duplicate-free list of $l$ siblings at arity $P$, the actual word on the nondegenerate collective and contrast planes has the common parity sign and angles $2\arcsin(\sqrt{1-l/P}/P)$ and $2\arcsin(1/P)$ up to orientation. Squaring removes the sign. On the $d_P$ clock, $l/P\to\rho$ gives rates $\sqrt{1-\rho}$ and $1$. For fixed $l\ge2$ their limiting fast rates coincide while the relative phase survives on a scale of order $P^2$ steps. At $l=P$ the collective chart vector vanishes. It cannot supply a normalized vacuum. An increasing number of contrast directions for this one list therefore supplies multiplicity at one rate. These two oriented branches alone cannot give the continuum of §3. Other words and sectors remain open.

## Source locators

* Under `PHASE_III/` see `Phase3_0199/GenesisFoilAdjacentTransport.lean` (chart pairing), `Phase3_0200/FoilNativeFlow.lean` (actual iterate and read), `Phase3_0201/FoilO4GlobalClock.lean` (sharp commutator scale), `Phase3_0212/CL95ActualSiblingList.lean` (`ff_ew_sibling_actual_list`).
* Under `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/` see `FoilCandidate/{FoilFlowBridge,FoilChordClock,FoilChordClockRate,FoilSemiclassicalOscillator,CommonReferenceClock}.lean`, especially `observed_exact`, `chord_scaled`, `actual_commutator_action_scale`, `ff_ew_common_clock_actual_read`, and `Bridge/SiblingBeat/{SiblingBeat,SiblingSpectrumEvaluation,ActualSiblingBoundary}.lean`.
* For §2, the sector order, nested action, orthogonality, response and complex structure are in `Interfaces/LocalGlobalBridge/Rootless_Global/` modules G537 (lines 14–35), G556 (line 94), G558 (lines 10–13 and 79), G564 (lines 10–24), G571 (lines 10–25). Use `PHASE_III/Phase3_0101/AnglePersistence.lean` lines 49–70 and `PHASE_III/Phase3_0148/GenesisEdgePreparation.lean` lines 22–24 and 65–74.
* For §§2–4 see `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeCStarCore.lean` lines 61–65 and `Bridge/CompactIdeal/OmegaCompactClosure.lean` under the same bridge root. For the native base change use `Interfaces/LocalGlobalBridge/Rootless_Global/G568HaarResponseCovariance.lean`, `Interfaces/LocalGlobalBridge/ConsolidatedR73/HilbertBridges.lean` lines 85–92, `PHASE_III/Phase3_0148/GenesisEdgePreparation.lean` (`p3gp_sibling_disjoint`), `PHASE_III/Phase3_0151/SideChildHidden.lean` (`p3sh_unadmitted_disjoint`) and `knowledge/reports/PAPER_G/state/EscapeCharacterDraft.lean` (`g_escape_envelope`, `g_escape_sector`). The joint scaling argument is analytical and has no separate Lean certificate.
