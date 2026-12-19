# Which spectra survive a change of scale?

Analytical comparison with [CL-202](../PAPER_G/dynamics/binary/README.md) and [CL-203](../PAPER_G/dynamics/GLOBAL.md). The binary arm and its finite counts are inputs from CNNA. We use complex Hilbert spaces, spectral measures and several explicit external choices. These arguments have no Lean certificate.

## 1. A finite band test for the classical limit

Let $H_n\ge0$, $H_n\Omega_n=0$ for unit vectors, $\alpha_t=\operatorname{Ad}e^{itH_n}$ and $A_n=A_n^*$ bounded uniformly. Energies here are frequencies for the time parameter being tested. Write $\mu_n$ for the energy measure of $A_n\Omega_n$. Then

$$
c_n(t)=\frac{\langle\Omega_n,[A_n,\alpha_t(A_n)]\Omega_n\rangle}{2i}
=\int\sin(tE)\,d\mu_n(E).
$$

For $0<a<b$, Laplace transformation gives

$$
\frac{\mu_n([a,b])}{a+b}\le\int\frac{E}{ab+E^2}\,d\mu_n(E)
=\int_0^\infty e^{-\sqrt{ab}t}c_n(t)\,dt .
$$

Indeed $(E-a)(b-E)\ge0$ on this band, and the kernel is nonnegative elsewhere on the spectrum. If $c_n(t)\to0$ for every fixed $t$, dominated convergence empties every finite positive band. Tightness additionally excludes escape to infinite energy. With tightness the correlations differ from their zero-time values by a quantity tending to zero at each fixed time. This test concerns timelike correlations. Spacelike commutation alone does not give its hypothesis.

On the normalized O6 ladder truncated at $X_N$, $N\ge1$, set $aX_j=\sqrt j X_{j-1}$ for $j>0$, $aX_0=0$, $Q=\sqrt{\varepsilon/2}(a+a^*)$ and $P=i\sqrt{\varepsilon/2}(a^*-a)$. At count frequency $\omega>0$ the energy measure for $QX_0$ is $(\varepsilon/2)\delta_\omega$. For $\varepsilon N$ bounded the quadratures stay bounded. Their vacuum commutator vanishes in the limit $\varepsilon\to0$, although $[Q,P]=i\varepsilon(I-(N+1)|X_N\rangle\langle X_N|)$ may retain a norm defect. The fluctuation $Q/\sqrt\varepsilon$ keeps the positive atom by keeping the unequal-time commutator. Such an atom would still fail the continuous boost test in [Section 2](POINCARE.md).

On any commutative observable algebra with invariant state, the GNS involution $A\Omega\mapsto A^*\Omega$ is antiunitary and commutes with the canonical time implementation. Strong continuity then gives $JHJ^{-1}=-H$. Thus $H\ge0$ forces $H=0$ in this representation. The classical oscillator has a positive Hamilton function even though its Koopman evolution on a circle of fixed positive energy with uniform measure has frequencies $k\omega$ for all integer $k$. The spectral condition on a quantum representation and positivity of a classical energy function concern different operators.

## 2. Two distinct spacetime limits of exactly the same finite clocks

Take $n\ge2$, $K_n=\lfloor n^{3/2}\rfloor$, $N_n=n^2K_n$. Use the finite arm $X_0,\dots,X_{N_n}$ and the **same** time spectrum $E_j=j/n^3$ in both experiments. Write $j=kn^2+\ell$ with $0\le k<K_n$ and $1\le\ell\le n^2$ for the excited modes.

Choose the scalar positive shell representation of [Section 3](POINCARE.md) with $m=0$ or $m=1$, adjoining a fixed vacuum line. Identify $X_0$ with the unit vacuum $\Omega$. The shell has measure $\tfrac12\sqrt{E^2-m^2}\,dE\,d\Omega_{\rm ang}$. Divide polar angle and azimuth into $n$ equal intervals each. Every angular cell has diameter at most $3\pi/n$ on the unit sphere. Pick a direction $u_\ell$ in each cell.

For $k\ge mn$ map $X_j$ to the normalized indicator of angular cell $\ell$ and energy bin $[k/n,(k+1)/n)$. Assign it the finite four-momentum

$$
p_j=(E_j,\sqrt{E_j^2-m^2}\,u_\ell).
$$

For $k<mn$ assign $(E_j,0)$ and map the modes to any orthonormal family on the shell perpendicular to the cell indicators. The vacuum has momentum zero. This defines an isometry $J_n$ from the whole finite arm. The cell and vacuum projection $G_n$ tends strongly to $I$ by approximation of compactly supported continuous functions on shrinking cells with growing energy cutoff. Hence $P_n=J_nJ_n^*\to I$ strongly and the extra projection $P_n-G_n$ vanishes strongly.

Finite translations by the phases $e^{ip_j\cdot x}$ give exact unitary representations with forward-cone spectrum. On a good cell $|E-E_j|\le1/n$ and

$$
|\mathbf p-\mathbf p_j|\le\sqrt{|E^2-E_j^2|}+3\pi/\sqrt n
\le \sqrt2\,n^{-1/4}+3\pi/\sqrt n .
$$

Thus after embedding by $J_n$ and extending by zero, finite translations approximate $U(x)G_n$ on $G_n$ in operator norm uniformly for bounded $x$. On the extra modes only strong convergence is needed, with error on a fixed vector $f$ bounded by $2\|(P_n-G_n)f\|$ against $U(x)P_n$. The resulting translations converge strongly to $U(x)$, locally uniformly.

For each proper orthochronous Lorentz transformation let $D_n=P_nU(\Lambda)|_{P_n\mathcal H}$. Complete its polar partial isometry to a unitary $V_n$ on the finite subspace. By $(1-s)^2\le1-s^2$ for singular values in $[0,1]$,

$$
\|(V_n-D_n)P_nf\|^2\le\|(I-P_n)U(\Lambda)P_nf\|^2.
$$

This tends to zero locally uniformly in $\Lambda$ by compactness of the orbit of $f$ over compact parameter sets. Products converge strongly by uniform boundedness, also locally uniformly using the same compactness argument. Hence composition and covariance hold in the limit. No continuous finite choice or exact finite boost law is asserted.

The limiting mass operators $P_\mu P^\mu$ on the respective excited spaces are zero and identity. Even fixing the entire rescaled count spectrum therefore leaves inequivalent covariant positive-energy completions. The dimension, shell measure, spatial assignments, scale, embedding and boosts were supplied. This construction demonstrates compatibility under extra choices. It gives no intrinsic selection, local field net or derivation of the classical limit.

## 3. What happens to fixed responses?

For either embedding $J_n X_j\rightharpoonup0$ at every fixed $j>0$. In the massless case the support shrinks to zero energy, which has no atom on the shell. In the massive case the vectors eventually lie in $P_n-G_n$. Extend $J_n$ by zero from the remaining modes of the infinite arm.

For fixed $a$ in the CL-23 algebra, compress first to the infinite arm, obtaining $T$. By §1 of [CL-203](../PAPER_G/dynamics/GLOBAL.md) and the eventual scalar theorem `ff_ray_expr_eventual_scalar` in `PHASE_III/Phase3_0172/GenesisLateralNormObstruction.lean`, $T=\lambda I+C$ with $C$ compact. Indeed polynomial compressions are scalar modulo finite rank and this property passes to the norm closure with compact remainders. For $f\perp\Omega$, $J_n^*f$ tends weakly to zero by the basis test and boundedness. Thus $J_n T J_n^*f\to\lambda f$ in norm by compactness. On the vacuum the weak limit is $\langle X_0,TX_0\rangle\Omega$, with strong convergence exactly when $TX_0$ is proportional to $X_0$, since $\|J_nTX_0\|\to\|TX_0\|$. In particular $|X_j\rangle\langle X_0|$ for fixed $j>0$ has no strong limit.

A nontrivial observable limit needs scale-dependent responses or a different identification. The weak limits above need not preserve products. Even kinematic existence at positive energy does not transport the original algebra with its vacuum excitations.
