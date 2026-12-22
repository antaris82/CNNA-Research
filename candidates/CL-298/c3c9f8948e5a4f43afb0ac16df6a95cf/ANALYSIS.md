# Quantitative collision margins and orientation

## Stock and scope

The native stock already contains the exact obstruction:
BandLock.native_lock, survival_injective, exchange_requires_equal_width,
additive_lock, clock_lock. Distinct widths forbid a change of positive-band
mode if the summed spectral momentum and both lattice-phase products are
conserved. BalanceCone.no_one_sided and lower_bounds already forbid one-sided
causal repair of unequal visible mode totals at fixed form. These are not
new results of this candidate. The new Lean bridge converts the pointwise
obstruction into a quantitative test for a paired finite family and
separates signed phase readout from positive clock magnitude.

## Paired packet margin

Write E,p for the incoming two-mode spectral sums and F,q for the outgoing
sums. Denote d=E−F, h=p−q. The existing Match invariant gives

$$
 (E+p)(E-p)=(F+q)(F-q),\qquad d(E+F)=h(p+q).
$$

No external time or physical momentum is introduced. With
a_i=cl104A b_i and m_i=gap b_i, the stock band identities imply
a_i²+m_i²=1 and, for a unit spatial pair (x,y), p_i=a_i y and
e_i²=p_i²+m_i². Thus

$$
 (a_i e_i)^2-p_i^2=a_i^2m_i^2x^2\ge0.
$$

CollisionMargin.native_speed_cap proves both p_i≤a_i e_i and −p_i≤a_i e_i
on the positive native band; native_amplitude_lt_one proves a_i<1.
Use any common κ<1 with both a_i≤κ; the sum cap ±(p+q)≤κ(E+F) follows
for all four modes. With h=u−v, u,v≥0, factor_balance and split_cap imply
±d≤κ(u+v); no decidable sign or absolute-value function on TreeR is assumed.

Observed_mode_budget binds this to actual native Mode, BandLock.onBand,
and Match. Use the same nonnegative weights for paired modes. The Sample
lists encode already coupled pairs; their weights may represent quadrature
or the normalized spectral pushforward. The weighted sum theorem proves
±D≤κ(U+V), where D=Σw d, U=Σw u, V=Σw v and H=U−V. With u,v chosen as
positive and negative parts in the comparison measure (or any supplied
nonnegative decomposition), the two directional margins are

$$
 M_+=(1-\kappa)(U+V)-2V,\quad
 M_-=(1-\kappa)(U+V)-2U.
$$

Their maximum is (1−κ)(U+V)−2min(U,V). If either is strictly positive,
the weighted spectral defect does not lie in either causal cone. The
existing lower_bounds imply both incoming and outgoing auxiliary energy
budgets must be at least half that positive margin, assuming causal
extra channels. In Lean, packet_required proves the doubled lower bounds
for any finite List of weighted samples. Same-sign recoil leaves one
vanishing leakage budget. Opposite-sign leakage can cancel the entire
momentum defect: equal weights on (d,h)=(1/4,3/4) and (1/4,−3/4) have a
timelike mean. These are algebraic counterexamples, not a claimed
realizable preparation of the particular scattering channel.

The observed-mean alternative is

$$
 |H_{\rm obs}|-|D_{\rm obs}|-\eta_h-\eta_d>0 .
$$

finite_margin and ReflectionMargin.finite_required work with one signed
direction (reverse h for the opposite direction) and show each incoming
and outgoing budget is at least half any certified lower margin.
Errors must be derived separately from the actual finite observation.

## Recoil orientation

Use the existing positive free-band modes, common phase products, and
the reflected branch with positive null factors a=E1+p1, b=E2+p2,
u=E1−p1, v=E2−p2. Here a,b are null weights, not rotor amplitudes a_i.
Write c=cos W. The existing defect identity gives

$$
 Q_+(u+v)^2-Q_-(a+b)^2
 =2(1-c)(av-bu)(au-bv)
$$

with Q+ = width c a b and Q− = width c u v. On an approaching branch
av>bu, and with mass square m1²<m2², au<bv. If c<1 and Q−>0, the right side
is strictly negative. The stock analytic formula for Q− is the squared
width difference plus a nonnegative squared sine term; it is positive for
distinct rotor widths. The phase axis obeys g² Q−=Q+, hence
g(u+v)<a+b. Since the positive null sums have equal product before and
after collision, the opposite null sum increases. Thus h>0.
For reversed mass order the analytic sign argument reverses.

ReflectionMargin.reflection_sign_from_orientation derives the positive
orientation result on a native Match: aligned supplies the scale,
a positive reciprocal constructs g without choice, and native width
preservation and total-product theorems supply the balances. The theorem
states c<1, Q−>0, mass-order and initial orientation explicitly.
native_null_positive establishes the single-mode positive null bounds
for any native positive band. For the reverse-order sign case the
analytic argument and numerical controls are supplied, not a separate Lean
endpoint.

## Signed phase from the existing comparison port

The real second quadrature of the existing equal-parity same-cell read is
q = T cos k with T=m/E. For fixed positive a,m on the positive band and
c=cos ω, E=sin ω, the earlier CL-293 port calibration yields

$$
 a q E=m c,\quad c^2+E^2=1,\quad E>0 .
$$

SignedCollisionPhase.signed_calibrated reuses the earlier identity; the
new measured_phase/oriented_unique prove that identical signed read
determines (c,E) uniquely on this band. The algebra needs no angles and
uses only positive-factor cancellation. The mirrored spatial point
(−cos k,sin k) has the same shift and central-mode eigenproblem and
hence the same current and positive-clock reading from the same spinor,
but the signed cell read and trace reverse. For cos k>0 the two signed
reads are provably opposite in sign. This is not a new clock or physical
proper time.

On the classical branch, put B=(a/m)q=cot ω and f(B)=atan2(1,B).
Then |f'|≤1, |f''|=|2B/(1+B²)²|≤9/(8√3). Taylor's formula integrated
against the same normalized free-band measure gives

$$
 \left|\langle\omega\rangle-f\big((a/m)\widehat q\big)\right|
 \le {9\over16\sqrt3}\operatorname{Var}(B)+(a/m)\epsilon_q .
$$

Here q-hat is the measured signed average, with absolute error epsilon_q
to the ideal mean. A known support width W_B bounds the variance by W_B²/4.
A nonlinear map of a mean does not generally equal the mean of the phase;
the conditioning a/m worsens in the small-gap regime. Free input
and output windows require their own error budgets. These Taylor,
support and Fourier statements are analytic, not native Lean proofs.

## Checks and limitations

checks.py uses 125 exact rational positive-total boost fixtures and 15,625
weighted pairs (63127 counted rational predicates). They verify the cap,
factorization, sign, directional margin where applicable and robustness
against known observation errors. The independent numeric comparison
solves the other positive-band spectral root as in bands.md, not the
full contact-step evolution. It covers 441 points in each of the two
width orders around K=0.5, k1=0.5, and eight refinement samples.

For P1=16,P2=8, K in [0.49,0.51], k1 in [0.455,0.545], the analytic
branch has positive incoming relative velocity throughout:
A=a1/m1>1, B=a2/m2<5, sin k1>0.428 while |sin(K−k1)|≤0.055.
The two strict inequalities on A,B can be checked by rational squares
using the rotor definitions. Because the scaled spectral axis has fixed
mass order, recoil remains positive on this branch. The reverse width
order satisfies the same incoming derivative condition and opposite recoil.
The numbers below are the equal-weight grid of comparison modes,
not measurements of a propagated finite packet.

| P1,P2 | Mean d | Mean h | actual absolute margin | conservative cap margin |
| --- | ---: | ---: | ---: | ---: |
| 16,8 | 0.02778595 | 0.06160284 | 0.03381689 | 0.00179816 |
| 8,16 | −0.01957292 | −0.03839646 | 0.01882353 | 0.00112078 |

The phase transfer agrees before and after by construction, with means
0.28363337 and 0.18040594 in the two grids. The signed orientation test
is distinct from the spectral work balance. No actual replay of ramsey.py:
the reviewed repository contains the description and magnitude table,
not raw signed comparison windows or that script.

The conservative cap is not uniform under arity growth:
1−a_i=8λ_i(1−λ_i)→0, λ_i=(P_i−1)/P_i³. For fixed k1=0.5 and k2=0,
the central cap margin declines from approximately 0.001800 (16,8)
to 0.000001685 (128,64). At k1=2α1 where α1=arccos a1 it declines
from approximately 0.001732 to 0.0000000678. These finite controls are
not an asymptotic proof; physical calibration and verified tails are needed.

CL-298 remains partial: no new product-state ontology, no independently
selected global environment, no actual Ω energy or recoil map calibrated
to physical work, no finite-contact readout error certification and no
bound or radiation channel dynamics are established. The exact restriction
and new inequalities give conditions such a construction must meet,
not a universal violation of conservation.
