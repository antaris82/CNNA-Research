# One oriented response pulse: certified finite observation

## Scope

Reuse the precise bilaterally shifted two-channel coin from
`relational_motion/analysis/dispersion.md`, not the free-age transport from
`FreeFlight.lean`. The latter already has an exact ballistic coefficient
(4AB), but it does not execute the local bond and repeated cell mixes used here.
The Lean result `LocalImpulse.observed_after_kick` is a bond-to-actual-Ω
binding: apply the pulse on ((R_j,L_{j-1})), then the existing free word on a
window of radius (J+T). For (n≤T), all signed cell reads agree with the
lattice recurrence, the readout vanishes beyond (J+n), and the Ω energy
pairing on the whole state is conserved. Apply it separately to the two real
quadratures. It neither selects the pulse nor assumes or proves physical
coordinates or physical time. The Fourier calculation below is analytical
and not part of the Lean certificate.

## Exact drift, width, and finite-time error

Use (0<a,m<1), (a^2+m^2=1) and pulse (c=cos δ,s=sin δ).
After the first ordinary step and then the local bond pulse at (j=1),
the state, up to a scalar phase, has amplitudes (R_1=c,L_0=s,L_{-1}=i)
and normalization factor (1/\sqrt{2}). Let (ψ) denote that state.
At absolute comparison tick (n≥1), the state is (W^{n-1}ψ).
Let (X=i\partial_k), (A=iW^*\partial_k W). In the Fourier integral with
normalized Haar measure, (A) has operator norm one. Its band-diagonal
part is (V=(a\sin k)H/E^2), where (H=(W^*-W)/(2i)) and
(E^2=m^2+a^2\sin^2 k\). The pointwise off-diagonal Hermitian part is
a single complex entry and its conjugate. The geometric sum of its
conjugates under (W) has norm at most (1/m): each entry's multiplier
has modulus at most (2/|1-e^{2i\omega}|=1/E).

Consequently, for (Y_n=W^{*(n-1)}XW^{n-1}/n), telescoping yields
$$
  \|(Y_n-V)ψ\|≤B/n,\qquad B=\|Xψ\|+\|Vψ\|+1/m≤2+1/m.
$$
The first moment is the expectation of (Y_n) multiplied by (n).
For the variance, project onto ψ's orthogonal complement with (Q):
$$
 \frac{X_n}{n}=\langleψ,Y_nψ\rangle,\qquad
 \frac{\mathrm{Var}_n}{n^2}=\|QY_nψ\|^2.
$$
Writing (v_*=\langleψ,Vψ\rangle), (σ_*^2=\|QVψ\|^2), contractivity of
(Q) and the reverse triangle inequality give the finite **width** error,
not just convergence:
$$
 \left|X_n/n-v_*\right|≤B/n,\qquad
 \left|\sqrt{\mathrm{Var}_n}/n-σ_*\right|≤B/n .
$$
In particular (\left|\mathrm{Var}_n/n^2-σ_*^2\right|≤2B/n+(B/n)^2), and
(\mathrm{Var}_n≥n^2σ_*^2/4) whenever (n≥2B/σ_*) and (σ_*>0).
The padded native window contributes **zero** additional truncation error
for this supported preparation. No estimate is asserted for an observation
that omits sites of the growing support without a separate tail bound.

Direct multiplication gives
(ψ^*Hψ=mc\cos k+a\sin k(-s^2+s\sin k)) and
(ψ^*ψ=1-s\sin k).
Odd terms integrate to zero (including the (\sin k\cos k) product).
Since the mean of (1/E^2) is (1/m) by (u=\tan k) on a quadrant,
the mean of (a^2\sin^2 k/E^2) is (1-m).
Also (V^2=(a^2\sin^2 k/E^2)I).
Thus
$$
 v_*=-(1-m)s^2,\qquad
 σ_*^2=(1-m)-(1-m)^2s^4≥m(1-m)>0 .
$$

## Distinct negative controls

* Reflect sites and apply ((R,L)\mapsto(-L,R)). This commutes with the
  free word on the lattice and carries the pulse bond ((R_1,L_0)) to
  ((R_0,L_{-1})); the local oriented pair rotation commutes with the
  same quarter-turn. The unpulsed circular initial spinor is fixed up
  to scalar phase. Hence spatial reflection negates the first moment
  and leaves the variance unchanged **at every tick**, not only in the limit.
* Reversing just the angle on the **same** bond changes the sign of the
  real (L_0) term. Its parity is opposite to that of both other initial
  terms, and free evolution flips parity at each tick. There is no
  common-site contribution to the energy linear in this term. Thus all
  site energies, including drift and width, are pointwise unchanged.
  Angle reversal and spatial reflection are not interchangeable.
* Pulse/no pulse have the same Ω norm energy; the mean of (H^2) is
  (m^2+a^2/2) in both cases. Yet a nonzero pulse changes drift and the
  packet broadens with strictly positive linear width. This rules out
  an independently localized fixed-width freely transported packet **in
  this family and for this readout**, not in all Ω responses.
  Spectral gap (m), low-band inverse curvature (m/a), and externally
  imposed pulse are three different data. This pulse supplies no dynamical
  donor, recoil, or elapsed clock. CL-298 and CL-299 contain the existing
  work and carried-clock comparisons; neither is superseded by this bound.
