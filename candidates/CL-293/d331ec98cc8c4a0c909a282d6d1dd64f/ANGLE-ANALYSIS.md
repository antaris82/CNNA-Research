# CL-293: Continuation of the phase and a uniform comparison window

This file is an analytical comparison, not a Lean theorem about sine, cosine, or a physical signalling experiment. Use the positive small branch with (a=cos\alpha\), (m=sin\alpha>0\), (p=asin k\), (E=sqrt{m^2+p^2}\) and (cos\omega=acos k\). The leading comparison speed (J=p/E\) is a spectral read; the packet interpretation still needs CL-292's group-velocity bridge.

## Same rest calibration, exact separation at a finite scale

The normalized clocks read (T=m/E\), (C=Tcos k\), and (P=(\omega-kJ)/\alpha\). At (k=0\) on this branch (E=m, \omega=\alpha,\ J=0\), so all equal one. At (k=\pi/2\), (E=1, \omega=\pi/2,\ J=cos\alpha\). Thus (C=0\), (T=sin\alpha\), (P=\pi(1-cos\alpha)/(2\alpha)\). For (0<\alpha<\pi/2\), (P/T=[\pi/(2\alpha)]\tan(\alpha/2)<1\) by the strict convexity of tangent on ([0,\pi/4]\) and its endpoint chord from zero to one. The three clocks therefore satisfy (0=C<P<T\). The two stock native antisymmetric response signals are verified by NativeMode's moving_disagreement. The correspondence of the third clock with this particular continued angle is analytic.

## Explicit common error

Assume (h=sqrt{\alpha^2+k^2}\le1\) and (k=\alpha u\) with (|u|\le U\). Define (v=k/h\), (t=\alpha/h\). The native cross-multiplied phase proof gives (h-kv=\alpha t\).

For (0\le|x|\le1\), (0\le x^2-sin^2x\le x^4/3\), which follows from (0\le |x|-|sin x|\le|x|^3/6\) and (|sin x|\le|x|\). Since (E^2=m^2+sin^2 k-m^2sin^2 k\),
(0\le h^2-E^2\le (\alpha^4+k^4)/3+\alpha^2 k^2\le h^4/2\).
Consequently (E\ge h/\sqrt2\) and (0\le h-E\le h^3/2\). Also
(|p-k|\le |k|^3/6+\alpha^2|k|/2\le h^3/2\).
The native positive angle satisfies (omega\le\pi E/2\le\pi h/2\). Thus (0\le\omega-E\le\omega^3/6<h^3\) and (|\omega-h|\le h^3\).

It follows that
[
  |J-v|\le 2h^2,\qquad |T-t|\le (4/3)h^2,\qquad
  |C-t|\le (4/3)h^2+k^2/2,\qquad |P-t|\le 3h^3/\alpha.
]
Indeed (|P-t|\le(|\omega-h|+ |k|,|J-v|)/\alpha\); (|C-T|\le k^2/2\) follows from (0<T\le1\). Therefore all three rates approach ((1+u^2)^{-1/2}\) with uniform errors of order (alpha^2\) in this window. For (P\) a uniform coefficient is (3(1+U^2)^{3/2}\). This holds under a bounded-ratio constraint; it says nothing about large (k/\alpha\) or clock offsets. The module ClockReadoutBound proves the positive-scale normalization of these errors when the two angle-dependent input estimates are supplied. It also proves a separate purely native chord-band bound for the actual neighbouring and cell readouts, without assuming an angular chart.

## Signalling and reference drift

In a two-way timestamp model the reported differences are ((d_++\theta,d_- -\theta)\), with outward and return delays (d_+,d_-\) and reference offset (\theta\). Nonnegative delays alone do not fix the offset: for (0<\delta\le d_+\), the shifted model ((\theta+\delta,d_+-\delta,d_-+\delta)\) is admissible and produces exactly the same readings. If the possible delay deformation varies from exchange to exchange, the ambiguity can vary too. EchoAmbiguity verifies precisely this inference failure. It neither assumes nor derives that all shifted delays arise on the Ω carrier. A preparation-independent synchronizer on actual overlaps would require a physical transmission/return law and constraints on delays and reference evolution, not merely three coincident rate limits.
