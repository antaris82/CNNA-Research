# Which observables can survive the classical limit?

Analytical comparison at CNNA revision `b958a992e8235a604a8268c74121b111e19ee896`. The two arguments below distinguish an obstruction on the actual adjacent cuts from an existence result on growing corners of the binary arm. Neither argument has a new Lean certificate.

## 1. An intrinsic small parameter, with an operational limit

Write $P_n,Q_n$ for the base and deep orthogonal projections of the adjacent R249 construction in the energy representation and $e_n$ for the unit angle witness. Put $p=n+2$, $\lambda_n=(p-1)/p^3$. The [native angle and normalization](../../../PHASE_III/Phase3_0101/AnglePersistence.lean#L49-L69), [operator commutator](../../../Interfaces/LocalGlobalBridge/Rootless_Global/G558HaarCompletionCommutator.lean#L10-L13) and [comparison theorems](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilSemiclassicalOscillator.lean#L12-L118) give

$$
P_ne_n=e_n,\quad P_nQ_ne_n=\lambda_ne_n,\quad
h_n=\mathrm{chord}(n)/4=\sqrt{\lambda_n(1-\lambda_n)}
=\|[P_n,Q_n]e_n\|,\qquad p h_n\to1.
$$

The [chord](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilChordClock.lean#L25-L39) measures the change of a double step on that plane. Arity varies here. Increasing depth in one fixed sector is a different operation. At fixed $t\ge0$ the sampled position converges to $x\cos t+y\sin t$. The limiting coordinate satisfies the harmonic oscillator equation and conserves $(x^2+y^2)/2$. The [two limits in CL-98](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/OscillatorAccess/ContinuumAccess.lean#L111-L145) distinguish a vanishing raw increment from the nonzero derivative $y$ when $y\ne0$. Total read error $o(h_n)$ suffices for that difference quotient. At error of order $h_n$ the [opposite phase test](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilRegionalLimit.lean#L116-L150) can already lose the sign. These statements concern selected readouts. They give no identification of $h_n$ with a dimensionful constant.

## 2. A sharp obstruction for the raw pair

Use the strict limit test of [Landsman, Moretti and van de Ven](https://arxiv.org/pdf/1909.10947), Definition 1.1 and (1.7), with the Poisson sign convention below. Their Theorem 3.4 uses symmetrized tensor powers. The necessary conditions used here follow from continuous sections of a field of C*-algebras, with classical fibre $C(X)$, and a dense Poisson *-subalgebra of symbols. For fixed symbols $f,g$ and linear *-preserving quantization maps $T_n$ require

$$
\|T_n(f)\|\to\|f\|_\infty,\quad
\|T_n(f)T_n(g)-T_n(fg)\|\to0,\quad
\left\|\frac{[T_n(f),T_n(g)]}{i\epsilon_n}-T_n(\{f,g\})\right\|\to0.
$$

Take $\epsilon_n/h_n\to c\in(0,\infty)$ and represent the two cuts in the same fibres with the witness bound retained. If $d_n=\|T_n(f)-P_n\|+\|T_n(g)-Q_n\|\to0$, then

$$
\liminf_n d_n/h_n\ \ge\ 1.
$$

Indeed $\|T_n(f^2-f)\|\to0$ implies $f^2=f$, likewise $g^2=g$. Leibniz gives $(1-2f)\{f,g\}=0$ and $(1-2f)^2=1$. Thus the scaled commutator must vanish in norm. For any orthogonal projection $P$, $\|[P,E]\|\le\|E\|$ by its off-diagonal blocks. Expanding around both projections gives $h_n\le o(h_n)+d_n+d_n^2/2$, proving the claim. In particular exact quantization of both cuts by fixed regular symbols fails.

The leading bound is sharp **on the angle plane**. Suppress indices and take $v=(Qe-\lambda e)/h$. This direction is the negative of the commutator direction in [CLOCKS §2](CLOCKS.md). Projection identities give an orthonormal pair $e,v$ with

$$
P=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
Q=\begin{pmatrix}\lambda&h\\h&1-\lambda\end{pmatrix}.
$$

Replacing $Q$ by $I-P$ costs $\sqrt\lambda=h/\sqrt{1-\lambda}$ and kills the bracket. The constant diagonal embedding of the two-point algebra in these matrix fibres realizes this trivial classical model. Thus norm convergence alone can discard the entire first-order effect. The argument leaves moving symbols, singular observables, averaging and other scales open.

## 3. A constructive alternative on the same represented algebra

There is a positive control on [Paper G's binary arm](../PAPER_G/dynamics/GLOBAL.md). Because the complex algebra contains the compacts, its corner on $X_0,\ldots,X_N$ is the full matrix algebra, with its own unit. Let $D X_j=jX_j$. Choose a taper and define

$$
J_+ X_j=\sqrt{(j+1)(N-j)}\,X_{j+1},\quad J_+X_N=0,\quad
J_-=J_+^*,\quad J_z=D-NI/2.
$$

The first formula is for $j<N$. If one requires $[J_+,J_-]=2D-NI$ for an upper shift with weights $w_j$, this extra condition forces the taper up to phases. Indeed $|w_{j-1}|^2-|w_j|^2=2j-N$ with $w_{-1}=w_N=0$ gives $|w_j|^2=(j+1)(N-j)$. Set $J_x=(J_++J_-)/2$, $J_y=(J_+-J_-)/(2i)$ and $S_a=2J_a/N$. Direct multiplication gives $[S_x,S_y]=2i S_z/N$ cyclically and $\sum_a S_a^2=(1+2/N)I$. The following supplies a classical limit with $\epsilon_N=1/N$ and $\{x,y\}=2z$ cyclically on the unit sphere. Compare the sphere fibres in [Moretti and van de Ven](https://arxiv.org/pdf/2005.04422), equations (1.17)–(1.22). We specify the normalization and prove the tests independently.

Quantize each polynomial on the sphere by first reducing powers of $z$ with $z^2=1-x^2-y^2$, then symmetrizing the corresponding matrix factors. This representative is unique by evaluation on both hemispheres above the open disk. The maps preserve the unit and involution. Reordering any fixed word costs $O(1/N)$ by boundedness and the commutator relations. Replacing the sphere relation costs the same. This proves asymptotic multiplicativity. Apply the commutator Leibniz rule **before** reordering. Each differentiated pair contributes exactly the coordinate bracket after division by $i/N$, and the remaining fixed words can then be reduced with $O(1/N)$ error. The sphere relation has zero bracket, so this gives the stated Dirac test.

For the norm upper bound take bounded matrix sequences modulo sequences tending to zero in norm. The images of the three coordinate sequences commute, are self-adjoint and have joint spectrum on the unit sphere. Functional calculus bounds the limsup by the supremum norm. For the lower bound identify $X_j$ with the normalized symmetric tensor of $j$ up spins among $N$ spin halves. Counting the flips gives the displayed $J_+$, hence $S_a$ is the mean of the corresponding Pauli matrices. In a product of identical unit spinors with Bloch vector $s$, the expectation of a fixed word tends to its value at $s$. Terms with repeated sites have fraction $O(1/N)$, all other terms factor exactly. Every $s$ on the sphere occurs. This proves the matching liminf. The sections generated by these sequences and norm-null sequences give the continuous field, since polynomials are dense at zero and the latter sequences include arbitrary single-fibre values.

Finally $D/N=(I+S_z)/2$ is positive. Its quantum evolution at scale $1/N$ is exactly the original count conjugation by $e^{itD}$. It multiplies $S_x+iS_y$ by $e^{it}$ and fixes $S_z$. Rotation preserves the reduction rule and symmetrization, so the evolution intertwines exactly with pullback by this classical rotation on every polynomial. Its Hamiltonian is $(1+z)/2$ with $\dot f=\{f,(1+z)/2\}$.

This constructs a continuous classical observable algebra and dynamics from a **chosen** family of growing corners and observables. The corner units vary, the taper and identification with a sphere are extra choices, and the spin action here has no established identification with the marked CNNA lifts. Choosing $N=n+2$ aligns $1/N$ asymptotically with $h_n$, but supplies no map between the two experiments. The positive Hamiltonian is bounded on this compact phase space. A relativistic energy-momentum spectrum, an intrinsic common time and a global classical limit of all Ω responses remain unproved.
