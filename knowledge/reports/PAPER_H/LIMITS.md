# Paper H · From finite clocks to a classical limit

**CL-209 and CL-210. Analytical working results.** What could a *common Lorentz-covariant physical time* mean? The covariant object is a translation action with energy and momentum. A future timelike observer $u$ reads the subgroup $t\mapsto U(tu)$ with generator $P\cdot u$. Covariance transports this subgroup to the one indexed by $\Lambda u$. A single direction fixed by every boost would have to vanish. Positive spectrum means joint support in the closed future cone, once the metric, time orientation and unitary implementation have been constructed. The energy of a classical trajectory is a separate quantity.

The present constructions give a common clock **conditional on a matching of modes**. They also exhibit different covariant limits of the same finite clocks. Thus the clock data tested here do not select a unique physical theory. The possibility that further CNNA relations select one remains open.

## 1. Three levels, two limits

| Level | Objects | Required comparison |
|---|---|---|
| Bottom, finite and discrete | A finite list of adjacent cuts, a finite response word, rational Gram matrices on active planes, finite O6 corners | Give actual inputs, operations, data precision and bounds for unread tails. A finite word applied to a completed vector still uses that vector as input. |
| Middle, families at increasing resolution | Preparation and readout maps, a clock increment, an action scale, a growing mode window and an error modulus | Prove dynamics and correlation estimates on the **same** probes. Specify how observables and states change with resolution. Control the first-order commutator before it disappears. |
| Top, classical continuum | A space of limiting values, a commutative observable algebra, a Poisson bracket, transported states and a Hamiltonian flow | Derive the space and equations from the selected families. Establish agreement of local charts, clocks and operational measurements before any spacetime interpretation. |

A quantum continuum can occur in the middle as a separate limit. It can retain noncommuting observables and a vacuum spectrum. Completing the Ω energy space, increasing arity, increasing depth, letting the number of modes grow, sending an effective action parameter to zero and taking long times are different operations. No exchange of their limits is implicit. Constructive versus classical logic is another distinction. See [LOGIC.md](LOGIC.md) for a delayed discrepancy invisible to any prescribed finite prefix and the exact WLPO, Markov and LPO boundaries.

### What the literature supplies

* [Landsman, Moretti and van de Ven](https://arxiv.org/pdf/1909.10947), Definition 1.1 and Theorem 3.4, give a continuous-field test and a particular many-body construction. [Moretti and van de Ven](https://arxiv.org/pdf/2005.04422), (1.17)–(1.22), give the sphere comparison. We state our bracket convention explicitly and prove the norm, product and bracket estimates on the chosen corners. The noncompact plane uses vanishing-at-infinity symbols.
* [Buchholz and Verch](https://arxiv.org/pdf/hep-th/9501063), §3, especially (3.3), (3.5) and (3.6), constrain scale-dependent families by localization and uniform continuity under the rescaled spacetime action. Their construction starts with relativistic structure. A quotient of moving CNNA matrices alone has neither those hypotheses nor that conclusion.
* [Fewster and Rejzner](https://arxiv.org/pdf/1904.04051), A3–A4, separate spacelike commutation from Poincaré covariance. A pre-existing internal action or a pair of commuting projections cannot substitute for either condition.

## 2. A joint time estimate on the actual finite modes

[The clock construction](CLOCKS.md) uses orthogonal adjacent R249 planes on one rebased carrier, with inverse words for negative times. For reference arity $P$, the count is $m_P(t)$ in chord units. For arity $Q$ the oriented phase per double step is $\theta_Q$. The common-rate criterion on bounded intervals is $P/Q\to\omega$ when both arities grow. A nonzero common frequency between two channels requires asymptotically equal arities on this schedule. A common time parameter allows unequal frequencies.

We now compare the actual finite history with **all** the finite O6 levels of [the spectrum experiment](SPECTRUM.md) at once. Set

$$
P=n^2,\quad M=n^2\lfloor n^{3/2}\rfloor,\quad
E_j=j/n^3,\quad Q_j=\lceil P/E_j\rceil\quad (1\le j\le M).
$$

Place one pair per $j$ in the disjoint enclosures of [CLOCKS §2](CLOCKS.md), also using a reference pair for the tick. Map the orthonormal O6 modes $X_j$ isometrically by $W_n$ to the negative-phase eigenlines of those rotations. Supply one unused stationary line for $X_0$. Write $D X_j=jX_j$ and $V_n$ for the parallel double response. Then

$$
\sup_{|t|\le T}\left\|V_n^{m_P(t)}W_n-W_ne^{-itD/n^3}\right\|=O_T(1/n).
$$

Indeed $E_j\le\sqrt n$, $Q_j\ge n^{3/2}$ and $0\le E_j-P/Q_j\le E_j^2/P\le1/n$. The ratios $Q\theta_Q/4$ and $P d_P/4$ equal $1+O(1/Q)$ and $1+O(1/P)$ respectively. Multiplication by $P/Q_j\le\sqrt n$ leaves absolute frequency error $O(1/n)$. Rounding adds at most $\max_j\theta_{Q_j}=O(n^{-3/2})$. Orthogonality turns the maximum phase error into the operator norm bound. Conjugation of any matrix in this window costs at most twice that bound times the matrix norm. This is a joint comparison before any infinite-dimensional limit. The different placements, signs, scaling of $D$, stationary line and correspondence $j\mapsto Q_j$ were specified. The estimate shows consistency of that choice. It does not derive it.

The rational calculation in [CLOCKS §2](CLOCKS.md) applies to each active plane. For this larger list the simple rounding error $h_{Q_j}$ there can be reduced to $h_{Q_j}/n^2$ by allowing multiples of $w'/n^2$. The total error on rational input coordinates is then $O(\sqrt M\,n^{-7/2})=O(n^{-7/4})$ by orthogonality. Complex eigenlines in the comparison can be treated by two real copies with the same bound up to a constant. This does not construct an intrinsic complex structure.

## 3. What covariance and positivity can recover

The [exact boost obstruction](POINCARE.md) excludes an unchanged nonzero count transition as physical time. The joint estimate avoids that obstruction by sending every fixed finite frequency label to zero and following growing sets of labels. On selected moving preparations one obtains a positive continuous energy spectrum. The signed real rotation contains both complex branches, so branch selection and the dimension of the ground space remain additional data.

In [SPECTRUM §2](SPECTRUM.md) exactly the same $D/n^3$ admits both mass zero and mass one as covariant strong limits with future spectrum. The low levels in the massive example escape every fixed probe. These models are distinguished by $P_\mu P^\mu$ on excitations. The joint estimate transfers their time comparison to the indicated response modes. Spatial translations and boosts still come from the chosen cells. The finite-step comparison uses the Schrödinger phase $e^{-itE}$, whereas translations used for observable conjugation have $U(te_0)=e^{itE}$.

There is a second loss of information. On the escaping placements of CLOCKS every fixed sector observable has trivial limiting dynamics, uniformly over the step count. On the other hand, for **any** bounded target operator $R$ in the shell model, $R_n=J_n^*R J_n$ is a finite arm matrix and

$$
J_nR_nJ_n^*=P_n R P_n\ \longrightarrow\ R
$$

strongly with adjoints, since $P_n\to I$ strongly. Finite products converge by uniform boundedness. Thus arbitrary moving matrices can reproduce whatever bounded probes were supplied. Strong convergence alone cannot select the physical probes. The compact inclusion underlying this observation also explains why the [local vacuum obstruction](POINCARE.md) on the fixed algebra need not transfer to a different scaling representation.

## 4. How the classical model is constructed

[The actual adjacent projections](CUTS.md) have a commutator of size at least $h_n$ in operator norm. Fixed regular classical symbols for both would be idempotents and have zero Poisson bracket. At a comparable deformation scale the combined approximation error is at least $h_n(1-o(1))$. This obstruction is sharp on the active plane.

Two positive constructions on growing O6 corners make the choice of readout testable.

1. [OSCILLATOR.md](OSCILLATOR.md) uses the action $I=hj$, compactly supported envelopes and finite shifts. Its classical algebra is $C_0(\mathbb R^2)$ with $\{x,y\}=1$. Coherent states converge on these probes and the count transports them by the exact Hamiltonian flow of $\omega I$. At unit speed the coordinates agree with the chord oscillator under the specified matching. Every fixed observable of the CL-23 algebra evaluated on these binary-arm states instead gives a single character on all nonzero limiting amplitudes.
2. [CUTS §3](CUTS.md) keeps the entire normalized count $j/N$ and adds a taper fixed by a specified spin commutator. Its classical algebra is $C(S^2)$ with positive bounded Hamiltonian $(1+z)/2$. The count rotates it exactly. The identification with a marked spin frame has not been made.

**A local relation between the two choices.** Write $B=\sqrt h\,a_N$ as in the oscillator chapter. For $h\to0$, $Nh\to\infty$ and $j\le R/h$ the tapered lowering operator $\sqrt{h/N}\,J_-$ has coefficient $\sqrt{hj}\sqrt{1-(j-1)/N}$ at $j>0$. Its difference from $B$ has norm on that window at most $R^{3/2}/(Nh)$. On the same window

$$
\frac{[\sqrt{h/N}J_-,\sqrt{h/N}J_+]}h=I-2D/N
$$

differs from identity by at most $2R/(Nh)$. Hence the sphere recovers the planar ladder and bracket under magnification near its lowest weight. With the original sphere normalization, $D/N\le R/(Nh)$ collapses to zero there. This comparison shows where the phase plane can be recovered and why the two global limits differ.

**Time bookkeeping.** The oscillator calculation uses generator $\omega D$ at fixed $\omega$ in the chosen units. On the very same fixed angular bands, $D/n^3$ instead gives $e^{-itk/n^3}\to1$ for each fixed offset $k$. Keeping a nonzero phase on this scale needs changing offsets or a new time calibration. At the classical level a fixed band with $k\omega\ne0$ also fails the boost test if required to be an exact norm-continuous spacetime observable. A calibrated oscillator trajectory can serve as an internal reading without being a translation eigenobservable of the full theory.

## 5. The remaining selection problem

A nontrivial commutative limit in an invariant state cannot have a positive nonzero canonical time generator in that state's cyclic representation. [SPECTRUM §1](SPECTRUM.md) quantifies the loss of each positive frequency band already at finite resolution. A classical Hamiltonian bounded below is compatible with this fact. Keep quantum fluctuations and their future spectrum separate from the classical flow.

The next discriminating test is to fix a family of bounded local reads and preparations by **native** refinement and transport, before choosing a target shell. Require the same cross-clock modulus, compatibility under changes of pin, nontrivial limiting correlations, a derived momentum action with continuous boosts, localization and a ground-state test. Compare the resulting families against the mass-zero and mass-one controls and the fixed-observable collapse. For a classical claim also derive the action scale, symbol maps, Poisson bracket and state propagation. If these conditions leave two inequivalent choices, identify the first unresolved datum. None of the constructions here establishes the emergence of three spatial dimensions, a universal physical second, a positive-energy local QFT or gravitational dynamics.

Finite checks are reproducible with Python 3 and the standard library. Run [clock_control.py](clock_control.py), [oscillator_control.py](oscillator_control.py) and [feedback/controls.py](feedback/controls.py) separately. Their exact identities check conventions and finite examples. They do not prove the limiting arguments.
