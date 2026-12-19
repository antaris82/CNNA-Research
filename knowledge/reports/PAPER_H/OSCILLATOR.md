# A classical phase plane from finite O6 windows

**Analytical comparison at `b958a992e8235a604a8268c74121b111e19ee896`.** There are two different answers for the very same preparations. Scaled, moving O6 readouts recover a classical oscillator, including its Poisson bracket. Every fixed observable in the represented CL-23 algebra loses all distinction between nonzero limiting amplitudes on this binary arm. Both assertions below concern a chosen family of observations. Neither asserts convergence of the entire Ω geometry.

## 1. What is given, what changes with resolution?

At a fixed binary lateral site take the orthonormal outgoing modes $X_j$. [CL-184–185](../PAPER_G/arm/README.md) give the native ladder and finite dyads, [CL-190–191](../PAPER_G/dynamics/count/README.md) the number operator $NX_j=jX_j$ and the conditional factorization. Choose the [unit prefix gains](../PAPER_G/dynamics/gain/README.md). Thus $aX_j=\sqrt j X_{j-1}$ for $j>0$, $aX_0=0$ and $a^*a=N$ on the finite arm. We use the represented complex space of [CL-203](../PAPER_G/dynamics/GLOBAL.md). All finite matrices below belong to its algebra $A$ by finite sums of dyads, extended by zero on the complement.

[FoilSemiclassicalOscillator.lean](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilSemiclassicalOscillator.lean#L12-L58) supplies a positive dimensionless sequence
$$
h_n=\mathrm{responseActionScale}(n)=\mathrm{chord}(n)/4,\qquad
h_n^2=(1-\lambda_n)\lambda_n,\qquad (n+2)h_n\to1.
$$
The square is the actual squared commutator response on the indicated R249 unit mode. Here $n$ changes arity. The O6 site stays binary. Using **this** sequence to scale the O6 readout is a new matching prescription. No identification of the two carriers follows. The proof works for every positive $h\to0$. This freedom includes $ch_n$ for every $c>0$.

Compress to indices $0\le j\le K=\lceil h^{-2}\rceil$, write $a_K,N_K$ for the compressions, and put $J=hN_K$, $B=\sqrt h\,a_K$. On this finite space
$$
B^*B=J,\qquad [B,B^*]=h(1-(K+1)|X_K\rangle\langle X_K|).
$$
The upper boundary forbids a norm limit of the bare bracket divided by $h$ to the identity. At fixed scaled action $I>0$ one probes $j\sim I/h$ below that boundary. Only $hK\to\infty$ is needed for the moving compactly supported tests below. The native square gain stays at $r=1$. The dimensionless $h$ plays the mathematical role of an effective Planck parameter.

## 2. A commutative limit with a nonzero Poisson bracket

Take finite sums of bands with fixed integer offset $k$. On the $k$th band choose a smooth compactly supported envelope $f$ of the scaled midpoint on $[0,\infty)$. For $k\ne0$ require $f$ to vanish on a neighborhood of zero. Define
$$
Q_h(f,k)X_j=f(h(j-k/2))X_{j-k}
$$
when both indices belong to the window and set the output to zero otherwise. The adjoint corresponds to $(\bar f,-k)$. These bands can be made from diagonal readings and powers of the shift. On a fixed annulus the lowering band weighted by $\sqrt{2I}$ differs from $\sqrt{2}B$ there by $O(h)$, by the mean value theorem. The midpoint prescription is our symmetric ordering choice.

Associate to the sum the symbol $F(I,\theta)=\sum_k f_k(I)e^{ik\theta}$. Offset addition accounts for the circle. All angles at zero are identified because the nonzero offsets vanish there. The quotient space is the plane via $x+iy=\sqrt{2I}e^{i\theta}$. The symbols form a conjugation-closed algebra separating points and vanishing nowhere collectively, hence are dense in $C_0(\mathbb R^2)$ by Stone–Weierstrass. For $\{x,y\}=1$ we have $\{I,\theta\}=1$ away from zero. The bracket extends across zero on these symbols.

**Norm estimates.** Write $Q_h(F)$ for the sum. For fixed symbols,
$$
\|Q_h(F)Q_h(G)-Q_h(FG)\|=O(h),\qquad
\left\|\frac{[Q_h(F),Q_h(G)]}{ih}-Q_h(\{F,G\})\right\|=O(h^2),\qquad
\|Q_h(F)\|\longrightarrow\|F\|_\infty .
$$
Indeed, for offsets $k,l$ and total midpoint $u=h(j-(k+l)/2)$ the product coefficient is $f(u-hl/2)g(u+hk/2)$. The reverse product changes both signs. The boundary terms vanish for small $h$ by the support conditions, with purely diagonal products exact. Taylor expansion gives the bracket coefficient $i(l f'g-kfg')$. The sum of the coefficient suprema bounds the operator norm.

For a lower norm bound, take normalized packets with coefficients $e^{ij\theta}$ on $\lfloor h^{-1/2}\rfloor$ consecutive indices starting at $\lfloor I/h\rfloor$ for $I>0$. Each fixed shift loses a vanishing fraction of entries and the envelopes converge uniformly on the packet to their values at $I$. Expectations tend to $F(I,\theta)$. At zero use $X_0$. For the upper bound apply the product estimate at fixed integer $m\ge1$ to $(Q_h(F)^*Q_h(F))^m$. If the largest absolute offset in $F$ is $d$, the symbol $|F|^{2m}$ has at most $4md+1$ coefficients, each bounded by $\|F\|_\infty^{2m}$. Take the upper limit in $h$, then $2m$th roots and $m\to\infty$.

Thus in the algebra of bounded matrix sequences modulo sequences tending to zero in norm, the closed algebra generated by these bands is isometrically $C_0(\mathbb R^2)$. Equivalently, take the closed section algebra generated by these sequences together with all norm-null sequences. Each finite fiber is a full matrix algebra and the quotient at infinity is this classical algebra. The norm convergence just proved extends to all sections by uniform approximation. Compare the continuous-field and Dirac tests in [Landsman, *Strict quantization of coadjoint orbits*](https://arxiv.org/abs/math-ph/9807027), with the Poisson sign convention stated above. No orbit theorem is used here.

## 3. Finite preparations and exact time transport

For $z=\sqrt{2I}e^{i\theta}$ normalize the finite vector with coefficients
$$
c_j=\frac{(z/\sqrt{2h})^j}{\sqrt{j!}},\qquad 0\le j\le K .
$$
Write $\psi_h(z)$ for the result. Its squared coefficients have the Poisson law of mean $\mu=I/h$ conditioned on $j\le K$. For $I>0$ the discarded probability is at most $\mu/(K-\mu)^2$ once $K>\mu$, by Chebyshev. Hence $hj\to I$ in probability. For each fixed $k>0$ the ratio $c_{j-k}/c_j=e^{-ik\theta}\sqrt{j(j-1)\cdots(j-k+1)/\mu^k}$ tends in probability to $e^{-ik\theta}$ on the bulk. In the expectation the ratio is conjugated. With missing entries set to zero, the mean of its squared modulus is at most one by shifting the sum. Cauchy–Schwarz bounds the contribution from any exceptional set by the square root of its probability times the envelope bound. Negative offsets follow by adjoints. At $z=0$ the state is $X_0$. Therefore
$$
\langle\psi_h(z),Q_h(F)\psi_h(z)\rangle\to F(I,\theta).
$$
The product estimate also gives vanishing variance for real symbols.

Choose $H_h=\omega J$ with $\omega>0$. The spectrum is nonnegative. By the index difference alone,
$$
e^{-itH_h/h}\psi_h(z)=\psi_h(e^{-i\omega t}z),\qquad
e^{itH_h/h}Q_h(F)e^{-itH_h/h}=Q_h(F(I,\theta-\omega t)).
$$
The expectation limit is uniform in all times for each finite sum because only unit phases multiply the errors. The resulting classical Hamiltonian is $\omega I$, with $\dot x=\omega y$ and $\dot y=-\omega x$. These are exact conditional evolutions using the chosen generator. The ratio $H_h/h=\omega N_K$ explains why shrinking $h$ does not fix a frequency.

At $\omega=1$ the position agrees with the independent [actual chord-clock limit](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilSemiclassicalOscillator.lean#L64-L121) at each fixed $t\ge0$ for the same $z$. Use a smooth radial cutoff equal to one around the chosen positive $I$ and zero near the origin to test $x$ by a band symbol. Thus the difference of these two readouts tends to zero under the stated matching. At the origin both give zero. Equality of both coordinates for all initial phases and all such times forces $\omega=1$ in chord units by differentiation. Actual identification of the preparations, clock units and transitions remains open. [CL-98](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/OscillatorAccess/ContinuumAccess.lean#L69-L110) explains the loss of reconstruction from a second position reading when $\sin t=0$.

## 4. Why the distinction between fixed and moving observables matters

There is one character $\chi$ of the chosen binary ray such that for every fixed $a\in A$ and every fixed $z\ne0$
$$
\sup_{t\in\mathbb R}\|(a-\chi(a)1)\psi_h(e^{-i\omega t}z)\|\to0 .
$$
For each finite polynomial the [binary ray lemma](../../../PHASE_III/Phase3_0172/GenesisLateralNormObstruction.lean#L111-L123) gives one scalar on all sufficiently high modes, taking a common threshold for the real and imaginary parts. Eventual scalars add, multiply, conjugate under adjoints by diagonal evaluation and have modulus bounded by the norm. They extend to a character on $A$. For $I>0$ every fixed initial segment has probability tending to zero, uniformly in time. Approximate a general $a$ in norm to conclude. At $I=0$ the vacuum expectation remains, distinguished from the ray character by the first mode projection.

The ray character kills the compact operators. Each moving matrix also has zero character value, even when its moving-state expectation tends to a nonzero value. If the matrices of a nonzero symbol converged in norm to a fixed observable, its character value would have to vanish. Yet at any positive action and angle where the symbol is nonzero, the moving-state limit would then disagree. Continuity ensures such a point exists. A classical oscillator is accessible here only after specifying what is compared across resolutions. The quotient construction gives no selection of a common Lorentz time, no spatial momentum and no intrinsic map of the full response algebra to a classical spacetime.
