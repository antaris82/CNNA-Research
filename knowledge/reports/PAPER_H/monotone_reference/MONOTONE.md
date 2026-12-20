# A fixed monotone read from the existing gap spectrum

**New analytical work for CL-282.** Retain exactly the conditional weighted global group of [GLOBAL_TIME](../triple/GLOBAL_TIME.md) and its flat positive-energy representation [SPECTRAL_CLOCK](../active_reference/SPECTRAL_CLOCK.md). This is a classical comparison on the original completed carrier, not a native instrument, a new Hamiltonian, a physical time variable, or a claim that the Fourier extension exists as an independent physical system.

## 1. A fixed operator, without timed switching

On the derived complex representation let x(E) have values in the wandering multiplicity W, E in (0,2). Extend by zero outside the band and apply the Fourier isometry

    (Jx)(s) = (2 pi)^(-1/2) integral_0^2 e^(i E s) x(E) dE.

The variable s labels a comparison representation; no extra degree of freedom is being dynamically supplied. Plancherel gives J*J=I on the original carrier. The stipulated unitary U(t)=exp(-itH) gives J U(t)x(s)=Jx(s-t). Define the **same fixed positive contraction** M=J* chi_[0,infinity) J on that carrier. For each normalized x define p_x(s)=||Jx(s)||^2 and the read

    F_x(t) = <U(t)x,M U(t)x> = integral_{-t}^infinity p_x(s) ds.

Thus F_x'(t)=p_x(-t)>=0 and F_x(-infinity)=0, F_x(+infinity)=1. This is not a family of operations selected by the unknown time; M is fixed. For x nonzero, its compact-band Fourier integral is an entire vector-valued function (Cauchy--Schwarz on the finite band, exponential series). If p_x vanished on any interval, all scalar pairings with Jx would vanish identically, contradicting Plancherel. Consequently F_x is STRICTLY increasing for every normalized preparation, even where an isolated derivative vanishes. It is an injective read of the stipulated group parameter on each individual orbit. No asserted physical measurement, trigger, or probability distribution for an exclusive event is needed for this operator identity.

For t>s, U(t)* M U(t)-U(s)* M U(s) equals J* multiplication by the indicator of [-t,-s) J, hence is positive. Both asymptotic operator limits are strong, not norm: by translating any fixed packet arbitrarily far, the infimum and supremum of <x,Mx> on the unit sphere are 0 and 1. Thus ||M||=||I-M||=1, and all its conjugates have these norms. For actual harmonic sector projections P_{a,q}, fixed-support dispersion already excludes this nonvanishing read; M is not that local projector. More strongly, 0<F_x(t)<1 at every finite t and every unit x, so M cannot be ANY orthogonal projection (including zero or identity). It is an unsharp effect. Classically it extends to the covariant positive-operator measure J* chi_B J on Borel sets B. Calling its quadratic energy read a probability for a physical measurement requires an additional measurement theory.

## 2. The read uses the old collective gaps, not a new oscillator

Use the previous gap operator L_d, C_d(x)=<x,L_d x>, with the convention that the complex pairing is linear in its second entry. By expanding the squared Fourier norm and grouping E'-E=d,

    p_x(s) = (1/pi) Re integral_0^2 e^(ids) C_d(x) dd.

The integral is absolutely justified: x is L1 on the bounded band, hence the double integral of the product of its norms is finite. Thus the monotone read integrates the earlier gap family as a whole; no individual phase is privileged. It is not equivalent to observing infinitely many gap quadratures independently in one run.

Original edge e has orthogonal wandering components g_n, weights p_n=||g_n||^2, real profiles f_n(E)=pi^(-1/2)(4-E^2)^(1/4) U_n(E/2), and fixed phase (-i)^n. Orthogonality eliminates cross terms, so p_e(s)=sum_n p_n |J f_n(s)|^2 is even. For all original edge preparations simultaneously,

    F_e(0)=1/2,
    F_e(t)=1/2+(1/pi) integral_0^2 C_d(e) sin(dt)/d dd.

At d=0 use the continuous limit; |sin(dt)/d|<=|t| makes this integral well-defined. It is a common zero (half-read) with no fitted, edge-specific offset in this fixed Wold spectral trivialization. For |s|<=1, multiply J f_0(s) by exp(-is); the real part is at least (2 pi)^(-1/2) (1/2) integral_0^1 f_0(E)dE, since cos((E-1)s)>=cos(1)>1/2 throughout the full band and f_0 is positive. Since f_0>=1/sqrt(pi) on [0,1] and p_0>=29/36,

    F'_e(t)=p_e(-t) >= 29/(288 pi^2)   (|t|<=1).

Also ||Jx(s)||^2 <= 1/pi for every unit x by Cauchy--Schwarz on the band of length two. Therefore every unit orbit has |F_x(t)-F_x(s)|<=|t-s|/pi, and all original edge orbits have a uniformly nonzero local slope around the common zero. Every threshold in (0,1) is crossed exactly once by each orbit, but choosing a threshold other than half is still a choice, not a derived event time. The slope is not asserted globally bounded away from zero: the tails tend to zero in integrated mass. Exact plateau at a finite time is impossible.

The special Wold representation used here fixes a phase convention. An energy-dependent unitary gauge D(E) commuting with H changes the Fourier effect unless it preserves the chosen read. A scalar shift D(E)=exp(-iaE) moves the threshold origin. The spectral dynamics alone does not select M, the read orientation, the physical units, or a detector. The half-read calibration holds for the actual original edge family in the displayed convention; it is not gauge-independent emergent absolute time.

## 3. Fixed-gap loss versus recovery of a time reference

Take a normalized vector supported in a subinterval of energy width a<1. Then C_1=0 identically on the entire orbit. The fixed gap d=1 is never regenerated by U. Nevertheless F_x remains strictly monotone by Section 1. For the explicit flat spectrum x(E)=1/sqrt(a) times one unit wandering component on such an interval,

    p_x(s) = a/(2 pi) (sin(a s/2)/(a s/2))^2.

This test is an analytic comparison, not a new required input state. It shows the precise distinction between recovering an ordering signal from other remaining gaps and actually regenerating the lost d=1 phase. Moreover the slope bound a/(2 pi) tends to zero as a->0; there is no state-uniform time resolution. A claim of general autonomous restoration of the lost C_d is still false under U alone.

A further relational comparison does not require the common orbit parameter: for two normalized preparations define R_xy(b)=integral_R p_x(s)p_y(s+b) ds. Both densities belong to L1 intersection Linfinity, hence L2. Applying U(t) to both translates both densities identically and leaves R unchanged. If y=U(delta)x, then R_xy(b) is the autocorrelation of p_x at b-delta. Cauchy--Schwarz gives a maximum at b=delta, unique: any equality would make the nonzero L2 density periodic (equal translated norm and positive correlation), impossible for a nonzero L2 function on R. The offset is uniquely recoverable from the two densities with no common time input. This is comparison of complete read functions; it does not calculate the offset via any single native interaction or attract different references toward one another. It is conditional on both preparations lying on the same orbit.

## 4. Scope

This fixed monotone effect solves a mathematical ordering/readout problem for the stipulated continuous band. Its Fourier construction is the familiar covariant-time-observable mechanism; novelty claims about general quantum time POVMs are not appropriate. The specific new deductions are the combination with the actual weighted Ω spectral profiles, common half-read and uniform near-zero lower bound for original edges, and the contrast with fixed-gap loss. Fourier comparison does not add a physical clock, but the selected operator is not intrinsically produced by the competing responses. [RECORD](RECORD.md) proves why a sharp finite-time persistent write cannot simply be substituted for it within the same bounded group.

## 5. Native access boundary

The previous [finite horizon programmed access theorem](../regional_access/PROGRAM.md) applies with A=2M-I, a real self-adjoint contraction after realification. Therefore for any chosen compact set of evolving preparations, an already existing family of positive native words and harmonic energy reads approximates F without knowing the unknown time inside the chosen horizon. On an unbounded horizon the obstruction is maximal: for a fixed finite native word W and fixed harmonic P, the earlier dispersal argument gives ||P W U(t)x||^2 -> 0 as t -> +infinity, whereas F_x(t) -> 1. The uniform error on an entire future orbit is at least 1 for that proposed fixed supported energy read. Growth of the region still matters. By CL-280, compressing M on adequately growing regions gives small expectation error along each fixed orbit. Neither result implements the fixed global effect as one physical local measurement, nor chooses its changing approximation autonomously. Reversing the supplied group orientation exchanges the increasing and decreasing half-line reads; no intrinsic arrow is inferred from this algebraic choice.
