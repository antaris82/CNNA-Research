# An accessible phase must be distinguished from an invariant vector

This continues the **conditional** weighted Ω group and [its spectral representation](../phase_reference/SPECTRAL.md). In particular $S$ is the same pure isometry, $K=S-S^*$, $H=|K|$, $i=-J_0$, $U(t)=e^{-itH}$. The postulated strength distribution and sweep calibration are unchanged. The earlier finite passive reference is not asserted to embed into the following spectral read. All infinite-dimensional statements here are analytical.

## 1. A collective relative phase in the actual completed carrier

Use the positive half of the Wold sine transform with change of variable $E=2\cos\theta$. Absorb the positive Jacobian into wavefunctions so that the carrier is $\mathcal H=L^2((0,2),dE;W_\mathbb C)$ and $H$ acts by multiplication by $E$. The multiplicity space is the complexification of $W=\ker S^*$; this is a derived spectral representation rather than an extra dynamical system or tensor-factor preparation.

For $0<d<2$ define the partial shift
$$
(L_d\psi)(E)=\begin{cases}\psi(E+d)&0<E<2-d,\\0&2-d\le E<2.\end{cases}
$$
This bounded operator has norm one. The adjoint shifts oppositely with truncation. It transfers between actual energy intervals, not between distinct new systems. Direct substitution yields
$$
U(t)^*L_d U(t)=e^{-idt}L_d,\qquad
C_d(t):=\langle U(t)x,L_dU(t)x\rangle=e^{-idt} C_d(0).
$$
Its two Hermitian quadratures are $X_d=L_d+L_d^*$ and $Y_d=(L_d-L_d^*)/i$, with expectations $2\Re C_d,2\Im C_d$. Both are complex-phase invariant quadratic readings of the same state. The modulus of the signal is **constant**, not $t^{-5/2}$. The gap $d$ and the read are choices; the energy band $[0,2]$ itself follows from the earlier normalized generator. No new dynamical frequency is added to $H$.

## 2. A positive lower bound on every original single-edge preparation

The preceding equality alone could be vacuous. Do not prepare a specially matched two-band state. Start with the same edge unit $e$ used in SPECTRAL. In the spectral representation its orthogonal wandering components have weight
$$
p_n=\|P_W S^{*n}e\|^2,\quad \sum p_n=1,\quad p_0\ge29/36.
$$
After absorbing the Jacobian the scalar wavefunction on the $n$th component is $(-i)^n f_n(E)$, times $g_n=P_W S^{*n}e$, with
$$
f_n(E)=\pi^{-1/2}(4-E^2)^{1/4} U_n(E/2),\quad
\int_0^2 |f_n(E)|^2\,dE=1,
$$
where $U_n$ is the second-kind Chebyshev polynomial. The $g_n$ are mutually orthogonal by height. Thus the initial signal is real and is exactly
$$
C_d(0)=\sum_{n\ge0}p_n I_n(d),\qquad
I_n(d)=\int_0^{2-d} f_n(E) f_n(E+d)\,dE.
$$
Absolute convergence follows by Cauchy--Schwarz, $|I_n(d)|\le1$. For every $0<d\le1$ the first component is nonnegative, and on $[0,3/4]$,
$$
\big((4-E^2)(4-(E+d)^2)\big)^{1/4}
\ge (825/256)^{1/4}>4/3 .
$$
The last comparison follows from $825\cdot81>256^2$. Therefore $I_0(d)>1/\pi>1/4$, uniformly in $d$. Keeping the worst possible negative contribution from **all** other components gives
$$
\boxed{C_d(0)> \frac{29}{36}\frac14-\frac7{36}=\frac1{144}>0}
\qquad(0<d\le1).
$$
We only used the verified spectral weight bound, positivity of the original edge preparation, and $\pi<4$. This bound is deliberately conservative, not numerically fitted. At $d=1$ the two intervals are disjoint, and $|I_n(1)|\le1/2$ by Cauchy--Schwarz and $2ab\le a^2+b^2$, hence $C_1(0)>5/48$. This uniform nonvanishing read thus exists for *the original edge preparations*, not merely for a suitable artificially coherent input.

For unit $x,y$ and any contraction $L$, $|\langle x,Lx\rangle-\langle y,Ly\rangle|\le2\|x-y\|$, by adding and subtracting one mixed term. Since $U$ is an isometry, perturbing the initial edge by norm $<1/288$ cannot erase the uniform lower bound (with the gap reduced by twice the perturbation). In particular the opposite-phase perturbations with vanishing cost from the previous *local* signal do not apply to this collective one.

## 3. A nested phase family is an injective time read, conditional on its access

Take the dyadic sequence $d_n=2^{-n}$ from the half-band gap; binary halving is a chosen comparison, not a proof of unique native clock normalization. For each original edge,
$$
C_{d_n}(t)/|C_{d_n}(t)| = e^{-it/2^n}.
$$
If the readings at $t,s$ coincide for every $n$, then $t-s\in2\pi 2^n\mathbb Z$ for every $n$, forcing $t=s$. Equivalently $-\lim_{n\to\infty}2^n\Im(C_{d_n}(t)/|C_{d_n}(t)|)=t$. The sign and zero correspond to the earlier edge preparation and supplied orientation. There is also uniform separation in the *supremum over the observable family*: if $|t-s|\ge1$, choose $n$ with $1\le2^{-n}|t-s|<2$. The modulus of the read difference is then at least $2\sin(1/2)/144$. If $|t-s|\le1$, use $d_0=1$ to get at least $2\sin(|t-s|/2)/144$. This is mathematical stability under additive read errors, not an assertion that all noncommuting readings can be acquired on one preparation.

Any **finite initial segment** repeats with period $2\pi 2^N$ even though the full unitary state never has a nonzero exact period (absolute continuity). Reconstruction from small gaps alone magnifies fixed phase errors by factors $2^n$. The family is a global conditional clock coordinate, not a native implementation of a durable tick counter. Its existence does not derive $d=1$ as a physical constant: other gaps work, rescaling $K$ rescales the readings, changing the observation family changes the reconstruction. Both the common group and a choice of collective operators are still inputs.

## 4. The phase at the very band edge cannot be made an exact bounded clock of that frequency

If a bounded operator $A$ obeys $U(t)^* A U(t)=e^{-idt}A$ for all $t$, differentiate at zero (bounded $H$) to obtain $HA=A(H-dI)$. Polynomials and then continuous functional calculus imply that $A$ intertwines spectral projections with this energy translate, by approximating bounded indicators strongly. Thus it can act only from input energies in $[d,2]$ to output energies in $[0,2-d]$ for $d>0$. For $d=2$ those sets reduce to endpoints whose spectral projections vanish. Hence $A=0$, likewise for $d>2$. This gives a precise obstruction to turning the old asymptotic $-2$ frequency into an everywhere exact nonzero bounded eigen-read, without changing the model.

For $d=2-\epsilon$ and a fixed edge, Cauchy--Schwarz bounds the read by the product of the square roots of the two relevant spectral masses. SPECTRAL's lower-end bounded density and upper-end square-root density give $O(\epsilon^{5/4})$ as $\epsilon\downarrow0$. This applies to any norm-one eigen-read with such a frequency, and distinguishes nonzero gaps strictly inside the band from its spectral diameter. The new stable family is not a storage of the old edge-endpoint signal at its original frequency.

## 5. Does Ω write this phase into a regional detector?

No such inference follows. $L_d$ is noncompact: an orthonormal sequence in the input band is mapped isometrically to an orthonormal sequence in the output band. More generally, the earlier weak dispersal of $U(t)$ implies that every compact operator has expectation tending to zero. A fixed harmonic-sector read also disperses; any operator $P_{a,q} A P_{a,q}$ with bounded $A$ has expectation bounded by $\|A\|\|P_{a,q}U(t)x\|^2\to0$. Consequently the exact clock signal cannot be any fixed finite-rank or fixed-sector supported read on the specified carrier, nor a finite sum of such operators. Finite-rank approximations can converge strongly on fixed states but not in norm; in fact any compact approximation to $L_d$ has uniform-in-time read error at least $|C_d(0)|$ on this edge orbit. The earlier sublinearly growing sector obstruction extends by the same estimate to uniformly bounded supported readouts. Moving or more rapidly growing views have not been excluded.

For $d=1$, folding the band makes the two equal intervals into a two-level factor: $\mathcal H\cong L^2((0,1);W_\mathbb C)\otimes\mathbb C^2$, $H$ acts as $EI+\mathrm{diag}(0,1)$, $L_1=I\otimes|0\rangle\langle1|$. This exact comparison suffices to show the cost of a **supplied** ideal quadrature read: $X_1,Y_1$ are noncommuting Pauli directions. Under the stipulated nonselective sharp $X_1$ read, $\rho'=(\rho+X_1\rho X_1)/2$, hence $\operatorname{tr}(\rho' L_1)=\Re\operatorname{tr}(\rho L_1)$. The other phase quadrature is erased. A selected sharp outcome fixes the new quadrature sign and changes the state. This is not a derived detector or event law.

Furthermore if a unitary writing operation $V$ commutes with the group and a proposed record observable $R$ also commutes with the group, then
$$
\langle VU(t)x,RVU(t)x\rangle=\langle Vx,RVx\rangle .
$$
An invariant record cannot distinguish any states on that time orbit through such a covariant write alone. One can retain multiplicity labels in $W$ (the group acts identically on all copies), but this does not automatically transfer the evolving phase to those labels. The phase signals themselves have exactly constant modulus: zero stays zero, and differences between pre-existing relative phases merely rotate together. This gives no attraction/regeneration of a destroyed coherence. For a state supported wholly in a sufficiently narrow energy interval, $C_1=0$ forever. It is also possible to orient different phases by shifting the initial state along its orbit. Autonomous correction and reference generation have not been proved.

The new positive comparison eliminates the vanishing-signal issue for collective readouts and yields a mathematically reconstructible time coordinate for the stipulated preparations. The crucial next obligation is native **joint access**: construct the gap read from actual Ω operations in a moving/refining regional record, with control of error on the evolving inputs, and a mechanism transferring clock phase to a distinguishable persistent record while preserving global coherence. An independent clock, sharp measurement, initialized memory or switch must not silently be supplied. No Lorentz time, autonomous event selection, or Born distribution is established here.

**Continuation:** [Regional access and recording costs](../regional_access/README.md) develops sufficient growing-sector capture and finite programmed phase-read approximations on compact time windows. Autonomous control, regeneration and individual outcome remain separate open questions.
